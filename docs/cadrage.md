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

## Code exécutable : somme de contrôle (`src/ChecksumCode.v`, `proofs/`)
- `inet_sum(p, n)` lit `n` octets un par un (mots de 16 bits dans l'ordre du réseau, aucun alignement requis), accumule sur 32 bits, replie deux fois les retenues et rend `cksum` du tampon, pour toute longueur `n` ≤ 131074, impaire comprise (au-delà, l'accumulateur peut déborder). `ip_ok(p)` rend 1 si `rfc_ok` des 20 octets à `p`, sinon 0 : la somme seulement, ni version, ni `IHL`, ni longueur totale.
- Limites d'`ip_ok` : il ne vaut que pour un en-tête avec `IHL` = 5 (avec des options, la somme porte sur `IHL` × 4 octets) ; il accepte aussi le champ 0xFFFF quand la valeur calculée est 0, que `dec_ip` refuse (`ip_strict_vs_rfc`).
- `inet_sum` rend la valeur numérique du champ : l'appelant l'écrit octet de poids fort en premier (un `sh` direct sur RV32, petit-boutiste, inverse les deux octets).
- Source : `inet_sum_ok`, `ip_ok_ok` (`proofs/ChecksumC.v`). Binaire RV32IM, sémantique riscv-coq : `inet_sum_binary`, `ip_ok_binary` (`proofs/ChecksumE2E.v`) : retour à l'appelant, résultat dans `a0`, mémoire inchangée hors pile, journal d'entrées-sorties inchangé, seuls les registres sauvés par l'appelant modifiés. L'état final n'est pas décrit au-delà : ni `nextPc`, ni adresses exécutables, ni registres tous définis, ni trace présente ; deux appels de suite ne s'en déduisent donc pas.
- Hypothèses : code chargé, exécutable, à une adresse multiple de 4 ; `pc` à l'entrée de la fonction, `nextPc` = `pc` + 4 ; adresse de retour `ra` multiple de 4 ; registres `x1` à `x31` définis ; trace de fuite (`getTrace`) présente ; pile d'au moins `req_stack_net` mots, de taille multiple de 4, `sp` à son sommet ; tampon disjoint du code et de la pile ; arguments dans `a0` (et `a1`) ; tampon de `n` ≤ 131074 octets pour `inet_sum`, de 20 octets pour `ip_ok`.
- Témoins (`proofs/ChecksumWitness.v`) : en-tête IPv4 de la trame UDP de `spec/Test.v` accepté, le même avec un octet faux refusé, segment UDP de 25 octets avec pseudo-en-tête ; exécution calculée du binaire sur ces entrées et sur trois autres, dont une avec retenue au second repli.
- Base de confiance : noyau de Rocq, sémantique riscv-coq, énoncés ci-dessus, extensionnalité fonctionnelle et propositionnelle. Rien n'est mesuré ni exécuté sur matériel.

## Code exécutable : CRC-32 (`src/Crc32Code.v`, `proofs/Crc32*.v`)
- `crc32(p, n)` lit `n` octets un par un et fait huit pas par octet, sans table ni branchement sur les données ; il rend `crc32` du tampon (`spec/Crc32.v`), donc le CRC d'IEEE 802.3 (`crc32_poly`), pour toute longueur `n` < 2^32.
- Source : `crc32_ok` : terminaison, mémoire et journal d'entrées-sorties inchangés, sans axiome. Hypothèse : `n` octets lisibles à partir de `p`. L'indépendance du temps vis-à-vis des données n'est énoncée ni sur le source ni sur le binaire.
- Binaire RV32IM (`crc32_binary`, `proofs/Crc32E2E.v`), 224 octets, séparé de celui de la somme de contrôle : retour à l'appelant, `crc32` du tampon dans `a0`, qui satisfait aussi `crc_spec` ; mémoire inchangée hors pile, journal d'entrées-sorties inchangé, seuls les registres sauvés par l'appelant modifiés. Mêmes hypothèses machine et même base de confiance que pour `inet_sum_binary`, avec une pile d'au moins `req_stack_crc` = 13 mots et aucune borne propre sur `n`.
- La FCS s'écrit octet de poids faible en premier (`add_fcs`) ; ni l'écriture ni le contrôle de la FCS (`fcs_ok`) n'existent en code.
- Témoins (`proofs/Crc32Witness.v`) : exécution calculée du source par l'interpréteur de bedrock2 : "123456789" donne 0xCBF43926, tampon vide, tampon qui fait le tour des adresses, octet faux. Binaire (`proofs/Crc32E2EWitness.v`) : états initiaux concrets qui vérifient toutes les hypothèses de `crc32_binary` ("123456789", le même avec un octet faux, tampon vide) et exécution calculée depuis ces états.
- Contre-épreuves (`scripts/mutants-crc.sh`) : treize versions faussées du source, chacune compilée puis refusée par Rocq dans `crc32_ok` : polynôme (deux), valeur initiale, complément final, nombre de bits par octet (deux), bit testé, registre écrasé par l'octet, borne de boucle, pointeur fixe, boucle sans fin, écriture en mémoire (deux). Elles portent sur la preuve du source, pas sur celle du binaire ni sur la spécification.

## Non couvert
Pilote de carte, PHY, MAC matériel, anneaux DMA, interruptions ; préambule et délais ; VLAN, trames 802.3 à champ de longueur, trames géantes ; options et fragmentation IPv4, IPv6, ICMP, TCP ; table ARP, routage, filtrage des adresses (une source multidiffusée est acceptée). Hors somme de contrôle et CRC-32, les fonctions sont des spécifications exécutables dans Rocq : ni extraction, ni code C ou assembleur. Aucune mesure de vitesse. Un CRC n'est pas une protection contre un attaquant.
