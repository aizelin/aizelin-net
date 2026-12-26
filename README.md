# aizelin-net

**Français** · [English](README.en.md)

Projet 21 d'Aizelin : encodeurs et analyseurs de trames Ethernet II, ARP, IPv4 et UDP prouvés en Rocq, CRC-32 compris. Cadrage et limites : [docs/cadrage.md](docs/cadrage.md). Licence [Apache-2.0](LICENSE).

## État (sans axiome, sauf le binaire et ses témoins : voir Compilation)
- `spec/Bytes.v` : octets, entiers petit-boutistes et gros-boutistes, bits dans l'ordre de la ligne.
- `spec/Crc32.v` : CRC-32 défini par reste de polynômes, calcul bit à bit et par table prouvés égaux à cette définition ; toute rafale d'erreurs d'au plus 32 bits est détectée par le contrôle de la somme de trame (FCS), dans une trame de même longueur.
- `spec/Checksum.v` : somme de contrôle Internet (RFC 1071) ; dans une suite d'octets acceptée par le contrôle du récepteur (`rfc_ok`), changer un seul octet fait échouer ce contrôle (`byte_error_detected`).
- `spec/Frames.v` : UDP, IPv4 sans options, ARP, Ethernet II ; aller-retour prouvé dans les deux sens par couche. En-tête IPv4 : un octet faux est refusé. UDP : la somme émise passe le contrôle de la RFC 768, pseudo-en-tête compris ; un champ non nul incorrect est refusé, et, dans un segment à somme calculée, un octet changé aussi tant que le champ reçu n'est pas nul. Un champ mis à zéro signifie « somme absente » (permis par la RFC 768) : des données modifiées sont alors acceptées si la FCS est recalculée.
- `spec/Stack.v` : trame complète, bourrage compris (`dec_enc_frame`, `enc_dec_frame`, `burst_refused`).
- `spec/Test.v` : CRC-32("123456789") = 0xCBF43926, une trame UDP et une trame ARP analysées et réémises à l'identique, trames fautives refusées, limites montrées (motif de 33 bits, somme UDP absente).
- `src/ChecksumCode.v`, `proofs/` : code bedrock2 de la somme de contrôle (`inet_sum`) et du contrôle d'en-tête IPv4 (`ip_ok`), prouvé égal à `cksum` (tampon d'au plus 131074 octets) et `rfc_ok`, puis sur le binaire RV32IM du compilateur prouvé (`inet_sum_binary`, `ip_ok_binary`), mémoire inchangée hors pile, état final permettant un autre appel ; `ip_ok` ne vaut que pour `IHL` = 5.
- `src/Crc32Code.v`, `proofs/Crc32*.v` : code bedrock2 du CRC-32, bit à bit et sans table, prouvé égal à `crc32` pour toute longueur qui tient dans un mot, puis sur son binaire RV32IM (`crc32_binary`, `proofs/Crc32E2E.v`), tampon disjoint du code et de la pile, mémoire inchangée hors pile.

## Compilation
`bash scripts/build.sh` (Rocq 9.2 dans le `PATH`, ou dans le dossier donné par `ROCQ_BIN`) : échoue sur une preuve admise ou un axiome. Code et binaire : `bash scripts/build-impl.sh` (bedrock2 construit, dossier donné par `DEPS`, obligatoire) ; seuls axiomes admis, pour les théorèmes sur le binaire et les témoins : extensionnalité fonctionnelle et propositionnelle. `bash scripts/mutants.sh` (mêmes variables) soumet sept versions faussées du code de la somme de contrôle, toutes refusées par les preuves. `bash scripts/mutants-crc.sh` fait de même avec treize versions faussées du code du CRC-32, toutes refusées. Documentation : `python3 scripts/check-docs.py`.

## Limites
Il n'y a pas de circuit ; seuls la somme de contrôle, son contrôle d'en-tête et le CRC-32 existent en code exécutable, les autres fonctions ne s'exécutent que dans Rocq. Ni pilote, ni PHY, ni fragmentation, ni TCP. Liste complète dans [docs/cadrage.md](docs/cadrage.md#non-couvert).
