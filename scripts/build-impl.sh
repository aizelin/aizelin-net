#!/bin/bash
# Code bedrock2 (src/) et preuves (proofs/) ; WSL ou Linux, Rocq 9.2 et un bedrock2 construit.
# Variables : DEPS bedrock2 construit (obligatoire), ROCQ_BIN dossier de rocq (sinon celui du PATH), WORK dossier de travail
#             (defaut ~/net-impl), GUARD_KB plafond memoire, ONLY="module ..." pour ne compiler qu'une partie.
# Les .vo d'une compilation précédente sont effacés : ONLY doit nommer aussi les dépendances, et finit par PARTIEL, pas PASS.
# WORK est verrouillé pendant la compilation : une seconde compilation dans le même dossier échoue aussitôt.
# Échoue si la copie ou un module échoue, si ONLY est vide ou nomme un module inconnu, si une source contient un Admitted,
# un admit ou un axiome, si un fichier .v de spec/, src/ ou proofs/ n'est pas dans la liste, ou si Print Assumptions donne
# un axiome non prévu (permis : extensionnalité, dans *E2E et *Witness).
# Chaque théorème de la liste attendus() doit exister dans son module : un fichier produit ici, hors des sources, en demande les
# axiomes à Rocq (log/Axiomes_*.v), que les sources contiennent ou non un Print Assumptions. L'énoncé n'est pas contrôlé.
set -uo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
B=${DEPS:?indiquer DEPS, le dossier d\'un bedrock2 construit}; WORK=${WORK:-$HOME/net-impl}
export PATH="${ROCQ_BIN:+$ROCQ_BIN:}$PATH" TERM=dumb
ulimit -c 0
mkdir -p "$WORK" || exit 1
exec 9> "$WORK/.verrou" || exit 1
flock -n 9 || { echo "ECHEC $WORK : une autre compilation y est en cours (choisir un autre WORK)"; exit 1; }
rsync -a --delete --exclude '*.vo*' --exclude '*.glob' "$root/spec" "$root/src" "$root/proofs" "$WORK/" || { echo "ECHEC copie"; exit 1; }
cd "$WORK" || exit 1
rm -f {spec,src,proofs}/*.{vo,vos,vok,glob} || exit 1   # aucune dépendance périmée
FF="-Q $B/bedrock2/src/bedrock2 bedrock2 -Q $B/compiler/src/compiler compiler -Q $B/deps/riscv-coq/src/riscv riscv -Q $B/deps/coqutil/src/coqutil coqutil -Q spec AizelinNet -Q src AizelinNet -Q proofs AizelinNet"
ALL="spec/Bytes spec/Crc32 spec/Checksum spec/Frames spec/Stack spec/Test src/ChecksumCode proofs/Tactics proofs/ChecksumC proofs/Machine proofs/ChecksumE2E proofs/ChecksumWitness src/Crc32Code proofs/Crc32Lemmas proofs/Crc32C proofs/Crc32Witness proofs/Crc32E2E proofs/Crc32E2EWitness"
check="$root/scripts/check-rocq.py"; mkdir -p log || exit 1
attendus() { # théorèmes annoncés, par module
  case $1 in
    spec/Crc32) echo crc32_poly crc_spec_unique crc32_tab_correct burst_detected single_bit_detected ;;
    spec/Checksum) echo byte_error_detected ;;
    spec/Frames) echo ip_strict_vs_rfc ip_bad_sum_refused ip_wrong_field_refused ip_byte_error_refused dec_enc_udp enc_dec_udp \
      dec_enc_ip enc_dec_ip dec_enc_arp enc_dec_arp dec_enc_eth enc_dec_eth udp_strict_vs_rfc udp_sum_verifies \
      udp_emitted_verifies udp_bad_sum_refused udp_byte_error_refused ;;
    spec/Stack) echo dec_enc_frame enc_dec_frame burst_refused ;;
    proofs/ChecksumC) echo inet_sum_ok ip_ok_ok ;;
    proofs/ChecksumE2E) echo inet_sum_binary ip_ok_binary ;;
    proofs/ChecksumWitness) echo witness_ip_ok witness_ip_refused witness_udp_odd computed_runs ;;
    proofs/Crc32C) echo crc32_ok ;;
    proofs/Crc32Witness) echo crc_vecteur crc_vide crc_tour crc_faux ;;
    proofs/Crc32E2E) echo crc32_binary ;;
    proofs/Crc32E2EWitness) echo witness_crc witness_crc_faux witness_crc_vide computed_crc ;;
  esac
}
rocq_compile() { # source journal
  timeout 3000 python3 "$root/scripts/rocq-guard.py" ${GUARD_KB:-3500000} rocq compile -w -deprecated-since-9.0,-deprecated-from-Coq,-notation-overridden $FF "$1" > "$2.out" 2> "$2.err"
}
for f in spec/*.v src/*.v proofs/*.v; do
  case " $ALL " in *" ${f%.v} "*) ;; *) echo "ECHEC $f : absent de la liste"; exit 1 ;; esac
done
python3 "$check" sources spec/*.v src/*.v proofs/*.v || { echo "ECHEC sources"; exit 1; }
todo=$ALL
if [ -n "${ONLY+defini}" ]; then
  read -r -d '' -a only <<< "$ONLY"
  [ ${#only[@]} -gt 0 ] || { echo "ECHEC ONLY vide"; exit 1; }
  for m in "${only[@]}"; do
    case " $ALL " in *" $m "*) ;; *) echo "ECHEC ONLY : module inconnu $m"; exit 1 ;; esac
  done
  todo=
  for m in $ALL; do case " ${only[*]} " in *" $m "*) todo="$todo $m" ;; esac; done
fi
for m in $todo; do
  echo "== $m"; rm -f "$m.vo"; l="log/${m##*/}"
  rocq_compile "$m.v" "$l"; rc=$?
  cat "$l.out" "$l.err" | grep -v "^Warning\|deprecated\|tolerat\|higher level\|level at\|custom:\|Abbreviation\|output-directory"
  [ $rc = 0 ] && [ -f "$m.vo" ] || { rm -f "$m.vo"; echo "ECHEC $m (code $rc)"; exit 1; }
  case $m in *E2E|*Witness) ax="FunctionalExtensionality.functional_extensionality_dep PropExtensionality.propositional_extensionality" ;; *) ax= ;; esac
  python3 "$check" sortie "$m.v" "$l.out" $ax || { rm -f "$m.vo"; echo "ECHEC $m"; exit 1; }
  noms=$(attendus "$m"); [ -n "$noms" ] || continue
  M=${m##*/}; a="log/Axiomes_$M"
  { echo "From AizelinNet Require $M."; for t in $noms; do echo "Print Assumptions AizelinNet.$M.$t."; done; } > "$a.v" || exit 1
  rocq_compile "$a.v" "$a" && python3 "$check" sortie "$a.v" "$a.out" $ax ||
    { cat "$a.err"; rm -f "$m.vo"; echo "ECHEC $m : théorème attendu absent ou axiome non prévu"; exit 1; }
  echo "axiomes conformes : $noms"
done
n=$(wc -w <<< "$todo"); total=$(wc -w <<< "$ALL")
if [ "$n" -eq "$total" ]; then echo PASS; else echo "PARTIEL : $n modules sur $total compilés"; fi
