# Cadrage : trames Ethernet, ARP, IPv4 et UDP (projet 21)

**Français** · [English](cadrage.en.md)

## Périmètre
La partie d'une pile réseau minimale qui ne demande ni carte ni processeur : fonctions pures en Rocq sur des listes d'octets (`Byte.byte`), avec leurs preuves. Une trame commence à l'adresse de destination et finit par la somme de contrôle de trame (FCS) ; le préambule n'y est pas.

## CRC-32 (`spec/Crc32.v`)
- Référence `crc_spec` : complément du reste, lu à l'envers, de `X^32 M(X) + X^n (X^31 + ... + 1)` modulo le polynôme `G` d'IEEE 802.3, premier bit émis en plus haut degré. Le reste est défini par l'existence d'un quotient sur GF(2) et un degré inférieur à 32 ; il est unique (`crc_spec_unique`).
- `crc32_poly` : le calcul bit à bit satisfait la référence ; `crc32_tab_correct` : le calcul par table de 256 entrées lui est égal.
- `burst_detected` : dans une trame acceptée, toute erreur non nulle contenue dans 32 bits consécutifs, FCS compris, est refusée ; `single_bit_detected` en est le cas d'un bit. La borne est exacte : un motif de 33 bits égal à `G` n'est pas détecté (exemple dans `spec/Test.v`). La trame reçue doit avoir la même longueur ; les erreurs plus étendues ne sont pas traitées.

## Trames (`spec/Frames.v`, `spec/Stack.v`)
Pour chaque couche, `dec (enc x) = Some x` si `x` est bien formé, et `dec b = Some x` donne `x` bien formé et `enc x = b`. Pour la trame complète : `dec_enc_frame` et `enc_dec_frame`.
- **Bourrage** : une charge de moins de 46 octets est complétée. Les octets ajoutés sont un champ `fpad` de la trame analysée : c'est ce qui rend le second sens exact. `send` met des zéros ; un bourrage non nul est accepté et rendu visible. Un bourrage plus long que nécessaire est refusé.
- **IPv4** : `IHL` = 5, ni fragment ni bit réservé, longueur totale cohérente. Le champ de somme doit être exactement la valeur calculée. `ip_strict_vs_rfc` : le contrôle de la RFC 1071 accepte en plus la seule valeur 0xFFFF quand la valeur calculée est 0. `ip_wrong_field_refused` : toute autre somme est refusée ; `ip_byte_error_refused` : un octet faux n'importe où dans l'en-tête est refusé.
- **UDP** : longueur exacte, somme avec pseudo-en-tête (RFC 768), un résultat nul étant émis 0xFFFF. `udp_sum_verifies` et `udp_emitted_verifies` : la somme émise n'est pas nulle et passe le contrôle du récepteur, pseudo-en-tête compris ; `udp_strict_vs_rfc` : pour un champ non nul, ce contrôle n'accepte que la valeur calculée. `udp_bad_sum_refused` : un champ non nul incorrect est refusé ; `udp_byte_error_refused` : un octet changé dans un segment à somme calculée est refusé si le champ reçu n'est pas nul. Une somme absente (champ nul) est acceptée et signalée par `ucs = false` : des données modifiées sont alors acceptées si la FCS est recalculée.
- **ARP** : Ethernet et IPv4 seulement, requête ou réponse.
- **Ethernet II** : type d'au moins 1536, charge de 46 à 1500 octets.

## Non couvert
Pilote de carte, PHY, MAC matériel, anneaux DMA, interruptions ; préambule et délais ; VLAN, trames 802.3 à champ de longueur, trames géantes ; options et fragmentation IPv4, IPv6, ICMP, TCP ; table ARP, routage, filtrage des adresses (une source multidiffusée est acceptée). Les fonctions sont des spécifications exécutables dans Rocq : ni extraction, ni code C ou assembleur, ni mesure de vitesse. Un CRC n'est pas une protection contre un attaquant.
