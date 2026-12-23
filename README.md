# aizelin-net

**Français** · [English](README.en.md)

Projet 21 d'Aizelin : encodeurs et analyseurs de trames Ethernet II, ARP, IPv4 et UDP prouvés en Rocq, CRC-32 compris. Cadrage et limites : [docs/cadrage.md](docs/cadrage.md). Licence [Apache-2.0](LICENSE).

## État (sans axiome)
- `spec/Bytes.v` : octets, entiers petit-boutistes et gros-boutistes, bits dans l'ordre de la ligne.
- `spec/Crc32.v` : CRC-32 défini par reste de polynômes, calcul bit à bit et par table prouvés égaux à cette définition ; toute rafale d'erreurs d'au plus 32 bits est détectée.
- `spec/Checksum.v` : somme de contrôle Internet (RFC 1071) ; un octet faux est toujours détecté.
- `spec/Frames.v` : UDP, IPv4 sans options, ARP, Ethernet II ; aller-retour prouvé dans les deux sens par couche.
- `spec/Stack.v` : trame complète, bourrage compris (`dec_enc_frame`, `enc_dec_frame`, `burst_refused`).
- `spec/Test.v` : CRC-32("123456789") = 0xCBF43926, une trame UDP et une trame ARP fabriquées par la pile de Linux, trames fautives refusées.

## Compilation
`bash scripts/build.sh` (Rocq 9.2, switch opam `riscv-verified`) : échoue sur une preuve admise ou un axiome. Documentation : `python3 scripts/check-docs.py`.

## Limites
Ni pilote, ni PHY, ni fragmentation, ni TCP ; pas de code extrait. Liste complète dans [docs/cadrage.md](docs/cadrage.md#non-couvert).
