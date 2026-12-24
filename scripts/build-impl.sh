#!/bin/bash
# Code bedrock2 (src/) et preuves (proofs/) ; WSL ou Linux, Rocq 9.2 et un bedrock2 construit.
# Variables : DEPS bedrock2 construit (defaut ~/int-neuf/deps/bedrock2), ONLY="Module ..." pour ne compiler qu'une partie,
#             WORK dossier de travail (defaut ~/net-impl), GUARD_KB plafond memoire.
# Échoue si un module ne compile pas, si une source contient un Admitted, un admit ou un axiome, si un fichier .v de src/
# ou proofs/ n'est pas dans la liste, ou si Print Assumptions donne un axiome non prévu (permis : extensionnalité, dans
# *E2E et *Witness).
set -uo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
B=${DEPS:-$HOME/int-neuf/deps/bedrock2}; WORK=${WORK:-$HOME/net-impl}
export PATH="${ROCQ_BIN:-$HOME/.opam/riscv-verified/bin}:$PATH" TERM=dumb
ulimit -c 0
mkdir -p "$WORK"; rsync -a --delete --exclude '*.vo*' --exclude '*.glob' "$root/spec" "$root/src" "$root/proofs" "$WORK/"; cd "$WORK"
FF="-Q $B/bedrock2/src/bedrock2 bedrock2 -Q $B/compiler/src/compiler compiler -Q $B/deps/riscv-coq/src/riscv riscv -Q $B/deps/coqutil/src/coqutil coqutil -Q spec AizelinNet -Q src AizelinNet -Q proofs AizelinNet"
ALL="spec/Bytes spec/Crc32 spec/Checksum spec/Frames spec/Stack spec/Test src/ChecksumCode proofs/Tactics proofs/ChecksumC proofs/Machine proofs/ChecksumE2E proofs/ChecksumWitness"
check="$root/scripts/check-rocq.py"; mkdir -p log
for f in src/*.v proofs/*.v; do
  case " $ALL " in *" ${f%.v} "*) ;; *) echo "ECHEC $f : absent de la liste"; exit 1 ;; esac
done
python3 "$check" sources spec/*.v src/*.v proofs/*.v || { echo "ECHEC sources"; exit 1; }
for m in ${ONLY:-$ALL}; do
  echo "== $m"; rm -f "$m.vo"; l="log/${m##*/}"
  timeout 3000 python3 "$root/scripts/rocq-guard.py" ${GUARD_KB:-3500000} rocq compile -w -deprecated-since-9.0,-deprecated-from-Coq,-notation-overridden $FF "$m.v" > "$l.out" 2> "$l.err"
  rc=$?
  cat "$l.out" "$l.err" | grep -v "^Warning\|deprecated\|tolerat\|higher level\|level at\|custom:\|Abbreviation\|output-directory"
  [ $rc = 0 ] && [ -f "$m.vo" ] || { rm -f "$m.vo"; echo "ECHEC $m (code $rc)"; exit 1; }
  case $m in *E2E|*Witness) ax="FunctionalExtensionality.functional_extensionality_dep PropExtensionality.propositional_extensionality" ;; *) ax= ;; esac
  python3 "$check" sortie "$m.v" "$l.out" $ax || { rm -f "$m.vo"; echo "ECHEC $m"; exit 1; }
done
echo PASS
