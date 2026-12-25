#!/bin/bash
# Sept versions faussées de src/ChecksumCode.v que proofs/ChecksumC.v doit refuser ; WSL ou Linux.
# Variables : celles de build-impl.sh (DEPS obligatoire ; ONLY et WORK sont fixés ici), DELAI_MUTANT secondes par module (600).
# Travaille dans une copie temporaire. Un refus est compté seulement si le code faussé compile et si Rocq donne une Error
# dans le lemme visé. Échec : motif introuvable, mutant accepté, arrêt par la garde ou le délai, dépendance absente.
set -uo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
: "${DEPS:?indiquer DEPS, le dossier d\'un bedrock2 construit}"
W=$(mktemp -d) || exit 1
trap 'rm -rf "$W"' EXIT
cp -r "$root/spec" "$root/src" "$root/proofs" "$root/scripts" "$W/" || exit 1
code=src/ChecksumCode.v
export DEPS WORK="$W/build" ONLY="spec/Bytes spec/Checksum src/ChecksumCode proofs/Tactics proofs/ChecksumC"
compile() { bash "$W/scripts/build-impl.sh" > "$W/sortie" 2>&1; }

echo "== code non faussé"
compile || { tail -n 30 "$W/sortie"; echo "ERREUR : le code non faussé ne passe pas"; exit 1; }
export GARDE_DELAI=${DELAI_MUTANT:-600}

mutant() { # nom lemme expression-sed
  local nom=$1 lemme=$2 log="$W/build/log/ChecksumC.err" ligne vu
  sed "$3" "$root/$code" > "$W/$code" || { echo "MUTANT $nom : sed a échoué"; exit 1; }
  cmp -s "$W/$code" "$root/$code" && { echo "MUTANT $nom : motif introuvable"; exit 1; }
  rm -rf "$W/build"
  compile && { echo "MUTANT $nom ACCEPTE"; exit 1; }
  # code 1 : erreur de Rocq ; la garde (137), le délai (124) ou un signal ne sont pas un refus de la preuve
  if grep -q '^GARDE' "$W/sortie" || ! grep -qx 'ECHEC proofs/ChecksumC (code 1)' "$W/sortie"; then
    tail -n 30 "$W/sortie"; echo "ERREUR : mutant $nom arrêté avant un refus de la preuve"; exit 1
  fi
  if grep -qE 'Cannot find a physical path|Unable to locate|Cannot load|makes inconsistent assumptions' "$log"; then
    tail -n 30 "$log"; echo "ERREUR : mutant $nom, dépendance absente ou périmée"; exit 1
  fi
  ligne=$(grep -m1 -B1 '^Error' "$log" | sed -nE 's|^File "(\./)?proofs/ChecksumC\.v", line ([0-9]+).*|\2|p')
  [ -n "$ligne" ] || { tail -n 30 "$log"; echo "MUTANT $nom : échec hors de la preuve"; exit 1; }
  vu=$(head -n "$ligne" "$W/proofs/ChecksumC.v" | sed -nE 's/^ *(Lemma|Theorem) +([A-Za-z0-9_]+).*/\2/p' | tail -n 1)
  [ "$vu" = "$lemme" ] || { tail -n 30 "$log"; echo "MUTANT $nom : erreur dans $vu, $lemme attendu"; exit 1; }
  echo "ok mutant $nom refusé : $lemme, ligne $ligne"
}

mutant second-repli-omis inet_sum_ok '0,/(s >> \$16);/{/(s >> \$16);/d}'
mutant octets-echanges   inet_sum_ok 's/((load1(p) << \$8) + load1(p + \$1))/(load1(p) + (load1(p + $1) << $8))/'
mutant queue-non-decalee inet_sum_ok 's/if n { s = s + (load1(p) << \$8) }/if n { s = s + load1(p) }/'
mutant queue-oubliee     inet_sum_ok 's/if n { s = s + (load1(p) << \$8) }/if n { s = s }/'
mutant borne-boucle      inet_sum_ok 's/while (\$1 < n)/while ($0 < n)/'
mutant longueur-entete   ip_ok_ok    's/inet_sum(p, \$20)/inet_sum(p, $18)/'
mutant ecriture-memoire  inet_sum_ok 's/r = \$65535 - s/store1(p, $0); r = $65535 - s/'
echo "PASS mutants"
