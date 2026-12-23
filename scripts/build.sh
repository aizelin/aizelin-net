#!/bin/bash
# Compile spec/ dans l'ordre de _CoqProject (Rocq 9.2, switch opam riscv-verified).  Sous WSL ou Linux.
set -euo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
export PATH="${ROCQ_BIN:-$HOME/.opam/riscv-verified/bin}:$PATH" TERM=dumb
cd "$root"
rm -f spec/*.vo spec/*.vos spec/*.vok   # pas de .vo d'une compilation précédente
log=$(mktemp); trap 'rm -f "$log"' EXIT
grep '^spec/' _CoqProject | tr -d '\r' | while read -r f; do
  echo "== $f"
  python3 scripts/rocq-guard.py "${GUARD_KB:-3500000}" rocq compile -Q spec AizelinNet "$f" < /dev/null
done 2>&1 | tee "$log"
# chaque Print Assumptions de Test.v doit répondre « clos »
want=$(grep -c '^Print Assumptions' spec/Test.v); got=$(grep -c '^Closed under the global context' "$log" || true)
[ "$want" -eq "$got" ] || { echo "axiomes : $got théorèmes clos sur $want" >&2; exit 1; }
python3 scripts/check-axioms.py --log "$log" spec
