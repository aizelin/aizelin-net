#!/bin/bash
# Treize versions faussées de src/Crc32Code.v que proofs/Crc32C.v doit refuser ; WSL ou Linux.
# Variables : celles de build-impl.sh (DEPS obligatoire ; ONLY et WORK sont fixés ici), DELAI_MUTANT secondes par module (600).
# Travaille dans une copie temporaire. Un refus est compté seulement si le code faussé compile et si Rocq donne une Error
# dans le lemme visé. Échec : motif introuvable, mutant accepté, arrêt par la garde ou le délai, dépendance absente.
# Arguments : noms de mutants à jouer (tous par défaut) ; une partie seulement finit par PARTIEL, pas PASS.
set -uo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
: "${DEPS:?indiquer DEPS, le dossier d\'un bedrock2 construit}"
W=$(mktemp -d) || exit 1
trap 'rm -rf "$W"' EXIT
cp -r "$root/spec" "$root/src" "$root/proofs" "$root/scripts" "$W/" || exit 1
code=src/Crc32Code.v
export DEPS WORK="$W/build" ONLY="spec/Bytes spec/Crc32 spec/Checksum src/ChecksumCode proofs/Tactics proofs/ChecksumC src/Crc32Code proofs/Crc32Lemmas proofs/Crc32C"
compile() { bash "$W/scripts/build-impl.sh" > "$W/sortie" 2>&1; }

echo "== code non faussé"
compile || { tail -n 30 "$W/sortie"; echo "ERREUR : le code non faussé ne passe pas"; exit 1; }
export GARDE_DELAI=${DELAI_MUTANT:-600}

choix=" $* " total=0 joues=0 connus=' '
mutant() { # nom lemme expression-sed
  local nom=$1 lemme=$2 log="$W/build/log/Crc32C.err" ligne vu
  total=$((total + 1)); connus="$connus$nom "
  case "$choix" in '  '|*" $nom "*) ;; *) return ;; esac
  sed "$3" "$root/$code" > "$W/$code" || { echo "MUTANT $nom : sed a échoué"; exit 1; }
  cmp -s "$W/$code" "$root/$code" && { echo "MUTANT $nom : motif introuvable"; exit 1; }
  rm -rf "$W/build"
  compile && { echo "MUTANT $nom ACCEPTE"; exit 1; }
  # code 1 : erreur de Rocq ; la garde (137), le délai (124) ou un signal ne sont pas un refus de la preuve
  if grep -q '^GARDE' "$W/sortie" || ! grep -qx 'ECHEC proofs/Crc32C (code 1)' "$W/sortie"; then
    tail -n 30 "$W/sortie"; echo "ERREUR : mutant $nom arrêté avant un refus de la preuve"; exit 1
  fi
  [ -f "$W/build/${code}o" ] || { echo "ERREUR : mutant $nom, ${code}o absent : le code faussé n'a pas été compilé"; exit 1; }
  if grep -qE 'Cannot find a physical path|Unable to locate|Cannot load|makes inconsistent assumptions' "$log"; then
    tail -n 30 "$log"; echo "ERREUR : mutant $nom, dépendance absente ou périmée"; exit 1
  fi
  ligne=$(grep -m1 -B1 '^Error' "$log" | sed -nE 's|^File "(\./)?proofs/Crc32C\.v", line ([0-9]+).*|\2|p')
  [ -n "$ligne" ] || { tail -n 30 "$log"; echo "MUTANT $nom : échec hors de la preuve"; exit 1; }
  vu=$(head -n "$ligne" "$W/proofs/Crc32C.v" | sed -nE 's/^ *(Lemma|Theorem) +([A-Za-z0-9_]+).*/\2/p' | tail -n 1)
  [ "$vu" = "$lemme" ] || { tail -n 30 "$log"; echo "MUTANT $nom : erreur dans $vu, $lemme attendu"; exit 1; }
  joues=$((joues + 1))
  echo "ok mutant $nom refusé : $lemme, ligne $ligne"
}

mutant polynome           crc32_ok 's/0xEDB88320/0xEDB88321/'
mutant polynome-a-l-endroit crc32_ok 's/0xEDB88320/0x04C11DB7/'
mutant valeur-initiale    crc32_ok 's/c = \$0xFFFFFFFF;/c = $0xFFFFFFFE;/'
mutant complement-omis    crc32_ok 's/r = c ^ \$0xFFFFFFFF/r = c/'
mutant sept-bits          crc32_ok 's/i = \$8;/i = $7;/'
mutant neuf-bits          crc32_ok 's/i = \$8;/i = $9;/'
mutant bit-teste          crc32_ok 's/(c & \$1)/(c \& $2)/'
mutant octet-ecrase       crc32_ok 's/c = c ^ load1(p);/c = load1(p);/'
mutant borne-boucle       crc32_ok 's/while n {/while ($1 < n) {/'
mutant pointeur-fixe      crc32_ok 's/p = p + \$1;/p = p + $0;/'
mutant boucle-sans-fin    crc32_ok 's/i = i - \$1/i = i - $0/'
mutant ecriture-tampon    crc32_ok 's/c = c ^ load1(p);/c = c ^ load1(p); store1(p, $0);/'
mutant ecriture-apres     crc32_ok 's/r = c ^ \$0xFFFFFFFF/store1(p, $0); r = c ^ $0xFFFFFFFF/'
for m in "$@"; do
  case "$connus" in *" $m "*) ;; *) echo "ERREUR : mutant inconnu $m"; exit 1 ;; esac
done
if [ "$joues" -eq "$total" ]; then echo "PASS mutants CRC : $joues"; else echo "PARTIEL : $joues mutants sur $total"; fi
