"""Compare the compiled bridge and finite-bag checks with Maude 3.5.1."""
import re
import subprocess
import sys

MODULE = """set show command off .
set show timing off .
fmod BAG is
  sort M .
  ops a b : -> M .
  op u : M M -> M [assoc comm] .
endfm
"""


def product(xs):
    return xs[0] if len(xs) == 1 else "u(" + ",".join(xs) + ")"


def main():
    bridge = subprocess.run([sys.argv[1], "--bags"], text=True, capture_output=True,
                            check=True, timeout=60)
    queries = []
    expected = []
    for line in bridge.stdout.splitlines():
        if not line.startswith("bag "):
            print(line)
            continue
        x, y, fixed, a, b, match, unify = map(int, line.split()[1:])
        left = product(["X:M"] * x + ["Y:M"] * y + ["a"] * fixed)
        right = product(["a"] * a + ["b"] * b)
        queries.extend([f"match [1] in BAG : {left} <=? {right} .",
                        f"unify [1] in BAG : {left} =? {right} ."])
        expected.extend([{1: "Matcher 1", 2: "No match."}[match],
                         {1: "Unifier 1", 2: "No unifier."}[unify]])
    oracle = subprocess.run(["maude", "-no-banner", "-no-advise"],
                            input=MODULE + "\n".join(queries) + "\nquit\n",
                            text=True, capture_output=True, check=True, timeout=60)
    if oracle.stderr.strip():
        raise RuntimeError(oracle.stderr)
    actual = re.findall(r"^(?:Matcher 1|Unifier 1|No match\.|No unifier\.)$",
                        oracle.stdout, re.MULTILINE)
    if len(actual) != len(expected) or len(expected) != 1880:
        raise RuntimeError(f"{len(actual)} Maude and {len(expected)} bridge decisions")
    for query, ours, theirs in zip(queries, expected, actual):
        if ours != theirs:
            raise RuntimeError(f"{query} bridge {ours}, Maude {theirs}")
    print(f"Maude agrees on {actual.count('Matcher 1')} matches and "
          f"{actual.count('No match.')} nonmatches, and on all unification decisions.")


if __name__ == "__main__":
    main()
