#include <lean/lean.h>
#include <stddef.h>
#include <stdint.h>

/* Two classes of Lean export are wrapped here (lean/ExportManifest.txt). The reply of a contract
 * export is specified by theorems and may be used as the answer: unpack_conjunction,
 * name_unifiers and the fourteen theory_* exports over the theory of a Tamarin file. The two others
 * are proposers with no contract: propose_unifier_names, whose output is only a proposal that
 * name_unifiers tests (tamarin_lean_self_name_unifiers), and apply_names, the specified reading
 * of a reply through the naming tables, which only tests call. */

/* The generated module initializer and export use the pinned Lean ABI. */
extern lean_object *initialize_tamarin_x2dalgebra_TamarinAlgebra_Runtime(uint8_t builtin);
extern void lean_initialize_thread(void);
extern void lean_finalize_thread(void);

/* Serialized exactly once by Rust's OnceLock, before any worker calls Lean. */
uint8_t tamarin_lean_initialize(void) {
    lean_object *result = initialize_tamarin_x2dalgebra_TamarinAlgebra_Runtime(1);
    if (!lean_io_result_is_ok(result)) {
        lean_dec(result);
        return 1;
    }
    lean_dec(result);
    lean_io_mark_end_initialization();
    return 0;
}

void tamarin_lean_thread_initialize(void) { lean_initialize_thread(); }
void tamarin_lean_thread_finalize(void) { lean_finalize_thread(); }

static lean_object *atom_array(const uint64_t *atoms, size_t length) {
    lean_object *array = lean_alloc_array(length, length);
    for (size_t i = 0; i < length; ++i) {
        lean_array_set_core(array, i, lean_box_uint64(atoms[i]));
    }
    return array;
}

/* Readers of the opaque replies below: an array of arms, each an array of rows of words.
 * The Rust guard owns such a reply until every requested row is copied. Empty rows are valid
 * separators. Copying one succeeds with length 0, even with a NULL output and capacity 0.
 * Invalid indices or insufficient capacity give 255 and length 0. */
size_t tamarin_lean_match_count(const void *result) {
    return lean_array_size((lean_object *)result);
}
size_t tamarin_lean_match_rows(const void *result, size_t answer) {
    lean_object *answers = (lean_object *)result;
    if (answer >= lean_array_size(answers)) return SIZE_MAX;
    return lean_array_size(lean_array_get_core(answers, answer));
}
uint8_t tamarin_lean_match_row(const void *result, size_t answer, size_t variable,
                             uint64_t *out, size_t capacity, size_t *length) {
    *length = 0;
    lean_object *answers = (lean_object *)result;
    if (answer >= lean_array_size(answers)) return 255;
    lean_object *rows = lean_array_get_core(answers, answer);
    if (variable >= lean_array_size(rows)) return 255;
    lean_object *row = lean_array_get_core(rows, variable);
    size_t size = lean_array_size(row);
    if (size > capacity) return 255;
    for (size_t i = 0; i < size; ++i)
        out[i] = lean_unbox_uint64(lean_array_get_core(row, i));
    *length = size;
    return 0;
}
void tamarin_lean_match_release(void *result) { lean_dec((lean_object *)result); }

typedef struct {
    const uint64_t *data;
    size_t size;
} whole_word_slice;


static lean_object *word_rows(const whole_word_slice *rows, size_t count) {
    lean_object *nodes = lean_alloc_array(count, count);
    for (size_t i = 0; i < count; ++i)
        lean_array_set_core(nodes, i, atom_array(rows[i].data, rows[i].size));
    return nodes;
}


/* Transfer the row array into the opaque row reader. */
static void *wrap_rows(lean_object *rows) {
    lean_object *outer = lean_alloc_array(1, 1);
    lean_array_set_core(outer, 0, rows);
    return outer;
}

/* Interruption of a long search (lean/TamarinAlgebra/Core/Interrupt.lean).

   The exports wrapped with an interrupt_watch take a function `poll : Unit -> Bool` and ask it
   at checkpoints in their searches. Their theorems are about a `poll` that is a function, so one
   whose first reply is false replies false every time, and the export then returns the specified
   answer. The closure built here is not a function: it replies true when it first observes the
   caller's flag or exceeds the budget of questions, and from then on every time. The compiled search
   then abandons its loops and returns something unspecified.

   What is trusted here: a reply is handed to the caller only if the closure replied false to every
   question of that call (`stopped` is still 0). Such a run cannot be told from a run with the
   constant function, so its result is the one the theorems describe. Every other reply is released
   unread and the call returns NULL (or status 4), with the reason in `stopped`.

   The caller owns the watch exclusively throughout the call. cancel may be NULL or point to a
   live byte. Concurrent writers must use one-byte atomic stores (Rust AtomicU8). The byte only
   signals cancellation, so a relaxed load suffices. Keep it nonzero until the call returns.
   budget 0 means no limit. asked and stopped are outputs and are reset by every call. */
typedef struct {
    const uint8_t *cancel;
    uint64_t budget;
    uint64_t asked;
    uint8_t stopped;
} interrupt_watch;

/* stopped: the request was cancelled, or the budget of questions is spent. */
#define WATCH_CANCELLED 1
#define WATCH_SPENT 2

static lean_object *watch_poll(lean_object *state, lean_object *unit) {
    interrupt_watch *watch = (interrupt_watch *)((uintptr_t)state & ~(uintptr_t)1);
    (void)unit;
    if (!watch->stopped) {
        watch->asked += 1;
        if (watch->cancel && __atomic_load_n(watch->cancel, __ATOMIC_RELAXED))
            watch->stopped = WATCH_CANCELLED;
        else if (watch->budget && watch->asked > watch->budget) watch->stopped = WATCH_SPENT;
    }
    return lean_box(watch->stopped != 0);
}

/* The closure Lean receives as `poll`. Its captured argument is the address of the watch with the
   low bit set, which Lean's reference counting takes for an unboxed scalar and never follows. The
   closure itself is consumed by the export, and nothing in a reply refers to it. */
static lean_object *watch_closure(interrupt_watch *watch) {
    watch->asked = 0;
    watch->stopped = 0;
    lean_object *closure = lean_alloc_closure((void *)watch_poll, 2, 1);
    lean_closure_set(closure, 0, (lean_object *)((uintptr_t)watch | 1));
    return closure;
}

/* The reply of a watched call, or NULL when the closure ever replied true. */
static void *watched_rows(const interrupt_watch *watch, lean_object *reply) {
    if (watch->stopped) {
        lean_dec(reply);
        return NULL;
    }
    lean_object *outer = lean_alloc_array(1, 1);
    lean_array_set_core(outer, 0, reply);
    return outer;
}

extern lean_object *tamarin_unpack_conjunction(lean_object *, uint64_t, uint64_t, uint64_t);

void *tamarin_lean_unpack_conjunction(const whole_word_slice *rows, size_t count,
                                      uint64_t limit, uint64_t lhs, uint64_t rhs) {
    return wrap_rows(tamarin_unpack_conjunction(word_rows(rows, count), limit, lhs, rhs));
}

extern lean_object *tamarin_name_unifiers(lean_object *, lean_object *, lean_object *, lean_object *,
                                          uint8_t, uint8_t);

/* Tables that name the variables a family of unifiers adds to its query. The reply of
   tamarin_lean_theory_unify is read through them; no other reading of it is specified.
   names holds two words for each variable row of the request, by the identifier of the row: the
   caller's identifier of the variable's name hint and its index. heads holds the identifier and
   sort words of the query variables in the order of the rows of every arm. ranges holds one row
   for each arm of the reply, with the identifier and sort words of the variables of its range in
   the order of first occurrence. proposal is empty or holds one row for each arm the caller keeps,
   with a hint and an index for each variable of the arm's range. nat is 0 when the caller's module
   has no sort of natural numbers; arms with a variable of that sort then get no table. Without a
   proposal the names have the hint 0 and indices above every index of the query; low lets the
   export use indices the query does not use where none are left above it.
   The reply is {0} (declined) or the status row {1}, the row heads and, for each arm that is kept,
   {arm, (identifier, sort, 0, hint, index | identifier, sort, 1, row, 0)...}: the variable becomes
   the variable with that hint and index, or it stands for the query variable in that row of the arm,
   whose binding is left out. */
void *tamarin_lean_name_unifiers(whole_word_slice names, whole_word_slice heads,
                                 const whole_word_slice *ranges, size_t range_count,
                                 const whole_word_slice *proposal, size_t proposal_count,
                                 uint8_t nat, uint8_t low) {
    return wrap_rows(tamarin_name_unifiers(atom_array(names.data, names.size),
                     atom_array(heads.data, heads.size), word_rows(ranges, range_count),
                     word_rows(proposal, proposal_count), nat != 0, low != 0));
}

extern lean_object *tamarin_propose_unifier_names(lean_object *, lean_object *, lean_object *,
                                                  lean_object *, lean_object *, lean_object *);

/* tamarin_lean_name_unifiers on a proposal that Lean makes itself (tamarin_propose_unifier_names,
   a proposer) for a reply of tamarin_lean_theory_unify with one arm. The naming export tests that
   proposal as it tests any other, so the tables are those of tamarin_lean_name_unifiers for that
   proposal. names, heads, ranges, nat and low are as there. order ranks the caller's hint
   identifiers by the caller's order of the hints. singles holds, for each query variable in the
   order of heads, the position in the range of the variable that is its whole image in the arm,
   or a larger number when its image is something else; counts holds the number of occurrences
   in the arm of each variable of the range. The result has two arms: the tables, and the proposal
   (no row when nothing was proposed, which leaves the tables those without a proposal). */
void *tamarin_lean_self_name_unifiers(whole_word_slice names, whole_word_slice heads,
                                      whole_word_slice order, const whole_word_slice *ranges,
                                      size_t range_count, whole_word_slice singles,
                                      whole_word_slice counts, uint8_t nat, uint8_t low) {
    lean_object *labels = atom_array(names.data, names.size);
    lean_object *rows = atom_array(heads.data, heads.size);
    lean_object *range = word_rows(ranges, range_count);
    /* Both exports consume their arguments, and these three go to both. */
    lean_inc(labels);
    lean_inc(rows);
    lean_inc(range);
    lean_object *proposal = tamarin_propose_unifier_names(labels, rows,
        atom_array(order.data, order.size), range, atom_array(singles.data, singles.size),
        atom_array(counts.data, counts.size));
    lean_inc(proposal);
    lean_object *tables = tamarin_name_unifiers(labels, rows, range, proposal, nat != 0, low != 0);
    lean_object *outer = lean_alloc_array(2, 2);
    lean_array_set_core(outer, 0, tables);
    lean_array_set_core(outer, 1, proposal);
    return outer;
}

extern lean_object *tamarin_apply_names(lean_object *, uint8_t, lean_object *);

/* The reply of tamarin_lean_theory_unify read through the tables of tamarin_lean_name_unifiers, in
   words: {0} when there is no reading, or the status row {1} and then, for each arm with a table,
   an empty row and one row {variable row, sort, tokens...} for each query variable the arm binds.
   A token {5 + sort, index, hint} is a variable of the range; the other tokens are those of
   tamarin_lean_theory_unify. The caller's reader is tested against this function. */
void *tamarin_lean_apply_names(const whole_word_slice *tables, size_t table_count, uint8_t nat,
                               const whole_word_slice *reply, size_t reply_count) {
    return wrap_rows(tamarin_apply_names(word_rows(tables, table_count), nat != 0,
                                        word_rows(reply, reply_count)));
}

/* The tamarin_lean_theory_* functions take the theory of a Tamarin file
   (lean/TamarinAlgebra/Theory/Theory.lean) instead of declaration words: flags (dh 1, xor 2, bp 4, mset 8,
   nat 16), the arities of the other free symbols (ids 16, 17, ...) and the number of user AC
   symbols (ids 16, 17, ...). Lean derives the declarations of every symbol from them. The rows
   and rules of a table are the user rules only, with node indices from 0; the rules of the
   enabled builtins are added by Lean. The terms of a call on a table are the rows of extra,
   numbered from 0, and root, roots and the node pairs of family index them. Arguments that are
   not those of a valid signature get the reply to a malformed packet. */

extern lean_object *tamarin_theory_unify(lean_object *, uint64_t, lean_object *, uint64_t,
                                         lean_object *, lean_object *);

/* The complete family of unifiers of the equations between the roots of rows: {1} and then, for
   each unifier, an empty row and one binding row per query variable. {1} alone means no unifier.
   {0} means a malformed packet or insufficient identifiers for the fresh variables of an answer
   (TotalUnifyWire.Packet.Overflows).
   NULL when the call was interrupted: see interrupt_watch. */
void *tamarin_lean_theory_unify(uint64_t flags, whole_word_slice free, uint64_t ac,
                                const whole_word_slice *rows, size_t count,
                                whole_word_slice equations, interrupt_watch *watch) {
    return watched_rows(watch, tamarin_theory_unify(watch_closure(watch), flags,
                        atom_array(free.data, free.size), ac, word_rows(rows, count),
                        atom_array(equations.data, equations.size)));
}

extern lean_object *tamarin_theory_maude_unify(lean_object *, uint64_t, lean_object *, uint64_t,
                                               lean_object *, uint64_t, lean_object *, lean_object *);

/* The port of Maude's unification algorithm (lean/TamarinAlgebra/Maude/Unify/MaudeUnifyExport.lean) on the packet of
   tamarin_lean_theory_unify, under the rank rows ranks: the ranks of the free, C and AC symbols by
   id (rows 0, 1, 2), of the operator of the name constants of each sort by sort code (row 3), and
   the variable symbol ranks (row 4) and sort indices (row 5) of the error sort at 0 and of each sort
   at its code plus one; a missing word counts as 0. A query variable's identifier is the code of its
   name and a name's identifier is the argument of its constant. fuel bounds the port's recursion.
   {1} and then, for each unifier, an empty row and one binding row per query variable, all in one
   order (Maude's slot order), the variables of the unifier numbered from the least identifier above
   the query's in the order of the port's output slots; {3} when the port ran out of fuel or an
   answer does not fit in words; {0} for a malformed packet. NULL when the call was interrupted: see
   interrupt_watch. */
void *tamarin_lean_theory_maude_unify(uint64_t flags, whole_word_slice free, uint64_t ac,
                                      const whole_word_slice *ranks, size_t rank_count,
                                      uint64_t fuel, const whole_word_slice *rows, size_t count,
                                      whole_word_slice equations, interrupt_watch *watch) {
    return watched_rows(watch, tamarin_theory_maude_unify(watch_closure(watch), flags,
                        atom_array(free.data, free.size), ac, word_rows(ranks, rank_count), fuel,
                        word_rows(rows, count), atom_array(equations.data, equations.size)));
}

extern lean_object *tamarin_theory_factored_unify(lean_object *, uint64_t, lean_object *, uint64_t,
                                                  lean_object *, uint64_t, lean_object *, lean_object *);

/* The Maude backend's free unifier on the packet of tamarin_lean_theory_unify, then the port of
   Maude's unification algorithm on the equations it leaves, each answer of the port composed with
   the free unifier's bindings (lean/TamarinAlgebra/Maude/Unify/MaudeUnifyFactored.lean). The rank
   rows are rows 0 to 5 of tamarin_lean_theory_maude_unify, then by identifier the code of the name
   of each variable (row 6), the argument of the constant of each name (row 7) and the place of each
   variable in the backend's order of variables (row 8), and a nonzero word 0 of row 9 where the
   free unifier is not run. fuel bounds the port's recursion. The reply is that of
   tamarin_lean_theory_unify, which the naming export reads; {3} when the port ran out of fuel or
   an answer does not fit in words; {0} for a malformed packet. NULL when the call was interrupted:
   see interrupt_watch. */
void *tamarin_lean_theory_factored_unify(uint64_t flags, whole_word_slice free, uint64_t ac,
                                         const whole_word_slice *ranks, size_t rank_count,
                                         uint64_t fuel, const whole_word_slice *rows, size_t count,
                                         whole_word_slice equations, interrupt_watch *watch) {
    return watched_rows(watch, tamarin_theory_factored_unify(watch_closure(watch), flags,
                        atom_array(free.data, free.size), ac, word_rows(ranks, rank_count), fuel,
                        word_rows(rows, count), atom_array(equations.data, equations.size)));
}

extern lean_object *tamarin_theory_unify_check(lean_object *, uint64_t, lean_object *, uint64_t,
                                               lean_object *, lean_object *, lean_object *,
                                               lean_object *);

/* Whether a proposed family of unifiers of the packet of tamarin_lean_theory_unify is a complete
   set of unifiers (lean/TamarinAlgebra/Unify/Total/UnifyFamilyCheck.lean). The family rows are those of a reply of
   tamarin_lean_theory_maude_unify after its status row: for each member an empty row, then one
   binding row per query variable, all members in one order. hints[j], when present, is the index of
   the member to try first for the member j of the family tamarin_lean_theory_unify replies; it
   orders the search only. {1}: accepted; {2, reason, index}: refused, the reason 1 (the rows of
   member index do not name the query's variables in the order of member 0, or those of member 0 do
   not name each of them once), 2 (a term of member index has no sort at or below its variable's), 3
   (member index is no unifier) or 4 (the member index of the total unifier's family is an instance
   of no member); {0} for a malformed packet or family. NULL when the call was interrupted: see
   interrupt_watch. */
void *tamarin_lean_theory_unify_check(uint64_t flags, whole_word_slice free, uint64_t ac,
                                      const whole_word_slice *rows, size_t count,
                                      whole_word_slice equations, const whole_word_slice *family,
                                      size_t family_count, whole_word_slice hints,
                                      interrupt_watch *watch) {
    return watched_rows(watch, tamarin_theory_unify_check(watch_closure(watch), flags,
                        atom_array(free.data, free.size), ac, word_rows(rows, count),
                        atom_array(equations.data, equations.size), word_rows(family, family_count),
                        atom_array(hints.data, hints.size)));
}

extern lean_object *tamarin_theory_unify_checked(lean_object *, uint64_t, lean_object *, uint64_t,
                                                 lean_object *, lean_object *, lean_object *);

/* The reply of tamarin_lean_theory_unify_check on the family, with hints the export computes
   itself, followed by the reply of tamarin_lean_theory_unify, from one run of the total unifier
   (lean/TamarinAlgebra/Unify/Total/UnifyChecked.lean, theoryUnifyChecked_eq). The first row is the check's reply, which
   is one row; the rows after it are the unifier's reply. NULL when the call was interrupted: see
   interrupt_watch. */
void *tamarin_lean_theory_unify_checked(uint64_t flags, whole_word_slice free, uint64_t ac,
                                        const whole_word_slice *rows, size_t count,
                                        whole_word_slice equations, const whole_word_slice *family,
                                        size_t family_count, interrupt_watch *watch) {
    return watched_rows(watch, tamarin_theory_unify_checked(watch_closure(watch), flags,
                        atom_array(free.data, free.size), ac, word_rows(rows, count),
                        atom_array(equations.data, equations.size), word_rows(family, family_count)));
}

extern uint8_t tamarin_theory_unify_exists(lean_object *, uint64_t, lean_object *, uint64_t,
                                           lean_object *, lean_object *);

/* Same packet as tamarin_lean_theory_unify. 1: a unifier exists; 2: none exists; 0: malformed
   packet; 4: the call was interrupted and decided nothing (see interrupt_watch). */
uint8_t tamarin_lean_theory_unify_exists(uint64_t flags, whole_word_slice free, uint64_t ac,
                                         const whole_word_slice *rows, size_t count,
                                         whole_word_slice equations, interrupt_watch *watch) {
    uint8_t reply = tamarin_theory_unify_exists(watch_closure(watch), flags,
                        atom_array(free.data, free.size), ac, word_rows(rows, count),
                        atom_array(equations.data, equations.size));
    return watch->stopped ? 4 : reply;
}

extern lean_object *tamarin_theory_match(uint64_t, lean_object *, uint64_t, lean_object *,
                                         lean_object *, lean_object *);

void *tamarin_lean_theory_match(uint64_t flags, whole_word_slice free, uint64_t ac,
                                const whole_word_slice *rows, size_t count,
                                whole_word_slice equations, whole_word_slice bindable) {
    return wrap_rows(tamarin_theory_match(flags, atom_array(free.data, free.size), ac,
                     word_rows(rows, count), atom_array(equations.data, equations.size),
                     atom_array(bindable.data, bindable.size)));
}

extern uint8_t tamarin_theory_match_exists(uint64_t, lean_object *, uint64_t, lean_object *,
                                           lean_object *, lean_object *);

/* 1: a scoped match exists; 2: none exists; 0: malformed packet. */
uint8_t tamarin_lean_theory_match_exists(uint64_t flags, whole_word_slice free, uint64_t ac,
                                         const whole_word_slice *rows, size_t count,
                                         whole_word_slice equations, whole_word_slice bindable) {
    return tamarin_theory_match_exists(flags, atom_array(free.data, free.size), ac,
                                       word_rows(rows, count), atom_array(equations.data, equations.size),
                                       atom_array(bindable.data, bindable.size));
}

extern uint8_t tamarin_theory_certify(uint64_t, lean_object *, uint64_t, lean_object *, lean_object *,
                                      uint64_t);

/* The certifier's verdict on the table of the theory, builtin rules and user rules, with the
   budget fuel (Lean's CertifyVerdict, the index of its constructor):
   1 accepted: the table decodes, is range restricted, convergent modulo the declared C and AC laws
     and has the finite variant property; every larger fuel accepts it too.
   0 rejected: no fuel accepts the table and every larger fuel rejects it. It is the reply to a
     malformed packet and may be the reply to any table, certified or not.
   2 out of budget: the work the fuel gives ran out before the certifier accepted. It claims
     nothing; a larger fuel may accept the table, reject it or run out again. */
uint8_t tamarin_lean_theory_certify(uint64_t flags, whole_word_slice free, uint64_t ac,
                                    const whole_word_slice *rows, size_t count,
                                    whole_word_slice rules, uint64_t fuel) {
    return tamarin_theory_certify(flags, atom_array(free.data, free.size), ac, word_rows(rows, count),
                                  atom_array(rules.data, rules.size), fuel);
}

extern uint8_t tamarin_theory_refute(uint64_t, lean_object *, uint64_t, lean_object *, lean_object *,
                                     uint64_t);

/* 1 proves that the table of the theory, builtin rules and user rules, decodes and is not
   convergent modulo the declared C and AC laws: the left side of one of its rules has two
   irreducible reducts that differ modulo those laws. fuel bounds the rewrite tree explored from
   each left side. 0 carries no information. */
uint8_t tamarin_lean_theory_refute(uint64_t flags, whole_word_slice free, uint64_t ac,
                                   const whole_word_slice *rows, size_t count,
                                   whole_word_slice rules, uint64_t fuel) {
    return tamarin_theory_refute(flags, atom_array(free.data, free.size), ac, word_rows(rows, count),
                                 atom_array(rules.data, rules.size), fuel);
}

extern lean_object *tamarin_theory_path_reduce(lean_object *, uint64_t, lean_object *, uint64_t,
                                               lean_object *, lean_object *, lean_object *, uint64_t,
                                               uint64_t);

/* Reduce on a table that is only range restricted: one rewrite path is followed. {1, term} is an
   irreducible reduct (not known to be unique), {2} an unsupported table or a reduct that lost a
   sort, {3} a request for more depth, {0} a malformed packet. NULL when the call was
   interrupted: see interrupt_watch. */
void *tamarin_lean_theory_path_reduce(uint64_t flags, whole_word_slice free, uint64_t ac,
                                      const whole_word_slice *rows, size_t count,
                                      whole_word_slice rules, const whole_word_slice *extra,
                                      size_t added, uint64_t root, uint64_t fuel,
                                      interrupt_watch *watch) {
    return watched_rows(watch, tamarin_theory_path_reduce(watch_closure(watch), flags,
                        atom_array(free.data, free.size), ac, word_rows(rows, count),
                        atom_array(rules.data, rules.size), word_rows(extra, added), root, fuel));
}

extern lean_object *tamarin_theory_reduce(lean_object *, uint64_t, lean_object *, uint64_t,
                                          lean_object *, lean_object *, lean_object *, uint64_t,
                                          uint64_t);

/* Reduce on the table that tamarin_lean_theory_certify accepted for the same flags, free, ac,
   rows and rules. The reply is {1, term} with the unique normal form, {3} a request for more
   depth, or {0} for a malformed packet. NULL when the call was interrupted: see
   interrupt_watch. */
void *tamarin_lean_theory_reduce(uint64_t flags, whole_word_slice free, uint64_t ac,
                                 const whole_word_slice *rows, size_t count, whole_word_slice rules,
                                 const whole_word_slice *extra, size_t added, uint64_t root,
                                 uint64_t fuel, interrupt_watch *watch) {
    return watched_rows(watch, tamarin_theory_reduce(watch_closure(watch), flags,
                        atom_array(free.data, free.size), ac, word_rows(rows, count),
                        atom_array(rules.data, rules.size), word_rows(extra, added), root, fuel));
}

extern lean_object *tamarin_theory_variant_check(lean_object *, uint64_t, lean_object *, uint64_t,
                                                 lean_object *, lean_object *, lean_object *,
                                                 lean_object *, lean_object *, uint64_t, uint64_t);

/* Check a proposed family of variants on the table that tamarin_lean_theory_certify accepted
   for the same flags, free, ac, rows and rules. roots index the observations in extra and each
   family row lists pairs (variable row, image row) of extra. The reply has one row: {1}
   accepted, {2, reason, member} rejected, {3} budget exhausted, {0} malformed packet. Only {1}
   accepts. NULL when the call was interrupted: see interrupt_watch. */
void *tamarin_lean_theory_variant_check(uint64_t flags, whole_word_slice free, uint64_t ac,
                                        const whole_word_slice *rows, size_t count,
                                        whole_word_slice rules, const whole_word_slice *extra,
                                        size_t added, whole_word_slice roots,
                                        const whole_word_slice *family, size_t members,
                                        uint64_t fuel, uint64_t work, interrupt_watch *watch) {
    return watched_rows(watch, tamarin_theory_variant_check(watch_closure(watch), flags,
                        atom_array(free.data, free.size), ac, word_rows(rows, count),
                        atom_array(rules.data, rules.size), word_rows(extra, added),
                        atom_array(roots.data, roots.size), word_rows(family, members), fuel, work));
}

extern lean_object *tamarin_theory_maude_variants(lean_object *, uint64_t, lean_object *, uint64_t,
                                                  lean_object *, lean_object *, lean_object *,
                                                  lean_object *, lean_object *, uint64_t,
                                                  lean_object *, lean_object *);

/* Maude's variants of the observations of tamarin_lean_theory_variant_check
   (lean/TamarinAlgebra/Maude/TheoryVariants/TheoryMaudeVariants.lean): the table words and observations of that call; the
   rank rows of tamarin_lean_theory_maude_unify and a row 6 with the ranks of list, cons and nil;
   fuel, which bounds every recursion of the search and its number of layers; and the equations
   of the Maude module (lean/TamarinAlgebra/Maude/Variants/MaudeVariantsExport.lean) as the rows of
   tamarin_lean_theory_maude_unify (module), where a row {5, children...} stands for the
   arguments of a fact, with the left and right side of each equation in module order (sides). {1, n}, then n rows that extend extra, then one family row per variant
   in Maude's order, as the family of tamarin_lean_theory_variant_check; a variant's variable k
   has the identifier 2^63 + k. {3, reason} when the search gave up or a check of it failed
   (the reason is advisory); {0} for arguments that are no signature or observations that do
   not decode. NULL when the call was interrupted: see interrupt_watch. */
void *tamarin_lean_theory_maude_variants(uint64_t flags, whole_word_slice free, uint64_t ac,
                                         const whole_word_slice *rows, size_t count,
                                         whole_word_slice rules, const whole_word_slice *extra,
                                         size_t added, whole_word_slice roots,
                                         const whole_word_slice *ranks, size_t rank_count,
                                         uint64_t fuel, const whole_word_slice *module,
                                         size_t module_count, whole_word_slice sides,
                                         interrupt_watch *watch) {
    return watched_rows(watch, tamarin_theory_maude_variants(watch_closure(watch), flags,
                        atom_array(free.data, free.size), ac, word_rows(rows, count),
                        atom_array(rules.data, rules.size), word_rows(extra, added),
                        atom_array(roots.data, roots.size), word_rows(ranks, rank_count), fuel,
                        word_rows(module, module_count), atom_array(sides.data, sides.size)));
}

size_t tamarin_lean_match_row_size(const void *result, size_t arm, size_t index) {
    if (arm >= tamarin_lean_match_count(result)) return SIZE_MAX;
    lean_object *rows = lean_array_get_core((lean_object *)result, arm);
    if (index >= lean_array_size(rows)) return SIZE_MAX;
    return lean_array_size(lean_array_get_core(rows, index));
}
