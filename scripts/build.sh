#!/bin/bash
# Compile spec/ dans l'ordre de _CoqProject (Rocq 9.2 dans le PATH, ou dans $ROCQ_BIN).  Sous WSL ou Linux.
set -euo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
export PATH="${ROCQ_BIN:+$ROCQ_BIN:}$PATH" TERM=dumb
cd "$root"
. scripts/attendus.sh
python3 scripts/test-check.py
python3 scripts/check-rocq.py sources spec/*.v
rm -f spec/*.vo spec/*.vos spec/*.vok   # pas de .vo d'une compilation précédente
log=$(mktemp); tmp=$(mktemp -d); trap 'rm -rf "$log" "$tmp"' EXIT
grep '^spec/' _CoqProject | tr -d '\r' | while read -r f; do
  echo "== $f"
  python3 scripts/rocq-guard.py "${GUARD_KB:-3500000}" rocq compile -Q spec AizelinNet "$f" < /dev/null
done 2>&1 | tee "$log"
# chaque Print Assumptions de Test.v doit répondre « clos »
want=$(grep -c '^Print Assumptions' spec/Test.v); got=$(grep -c '^Closed under the global context' "$log" || true)
[ "$want" -eq "$got" ] || { echo "axiomes : $got théorèmes clos sur $want" >&2; exit 1; }
# théorèmes attendus, demandés à Rocq par leur nom complet : présents et sans axiome
for M in Crc32 Checksum Frames Stack; do
  noms=$(attendus "spec/$M"); [ -n "$noms" ] || { echo "ECHEC spec/$M : aucun théorème attendu" >&2; exit 1; }
  a="$tmp/Axiomes_$M"
  { echo "From AizelinNet Require $M."; for t in $noms; do echo "Print Assumptions AizelinNet.$M.$t."; done; } > "$a.v"
  python3 scripts/rocq-guard.py "${GUARD_KB:-3500000}" rocq compile -Q spec AizelinNet "$a.v" < /dev/null > "$a.out" 2> "$a.err" &&
    python3 scripts/check-rocq.py sortie "$a.v" "$a.out" ||
    { cat "$a.err" >&2; echo "ECHEC spec/$M : théorème attendu absent ou axiome non prévu" >&2; exit 1; }
  echo "axiomes conformes : $noms"
done
python3 scripts/check-axioms.py --log "$log" spec
