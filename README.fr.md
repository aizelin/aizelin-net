> **Ce projet a déménagé** dans [aizelin-modules/net](https://github.com/aizelin/aizelin-modules/tree/main/net). Ce dépôt est archivé.

<div align="center">

# aizelin-net

**Français** · [English](README.md)

**Encodeurs et analyseurs de trames Ethernet, ARP, IPv4 et UDP, prouvés en Rocq, avec le code RV32IM prouvé de leurs sommes de contrôle.**<br/>
Analyser défait l'encodage, encoder défait l'analyse, et le contrôle CRC-32 refuse toute rafale d'erreurs d'au plus 32 bits.

[![Licence : Apache-2.0](https://img.shields.io/badge/licence-Apache--2.0-blue)](LICENSE)
![Rocq 9.2](https://img.shields.io/badge/Rocq-9.2-c2410c)
![Portée : spécification et code des sommes](https://img.shields.io/badge/port%C3%A9e-sp%C3%A9cification%20%2B%20code%20des%20sommes-283272)

[En bref](#en-bref) · [Fonctionnement](#fonctionnement) · [Théorèmes](#ce-qui-est-prouvé) · [Hypothèses](#ce-qui-est-supposé) · [Limites](#ce-qui-nest-pas-prouvé) · [Compilation](#compilation)

</div>

---

> [!IMPORTANT]
> **Ce n'est pas une pile réseau.** Seuls le CRC-32, la somme de contrôle Internet et le contrôle de somme d'un en-tête IPv4 existent en code machine. Les encodeurs et les analyseurs sont des fonctions qui s'exécutent dans Rocq. Il n'y a pas de pilote, et rien ici n'a été mesuré ni exécuté sur du matériel.

## En bref

| | |
|---|---|
| **Ce que c'est** | Une spécification Rocq de trames Ethernet II entières portant ARP, ou UDP sur IPv4, bourrage et somme de contrôle de trame (FCS) compris. Avec elle, le code bedrock2 de trois fonctions de somme, compilé en RV32IM |
| **Ce qui est prouvé** | L'encodage et l'analyse sont inverses l'un de l'autre, couche par couche et pour la trame entière. Le CRC-32 est le reste de polynômes d'IEEE 802.3. Les trois fonctions rendent la valeur spécifiée, jusqu'aux instructions RV32IM |
| **Ce qui est supposé** | Pour le code machine : le code est chargé et exécutable, les zones sont disjointes, la pile est assez grande et la machine suit la sémantique de riscv-coq |
| **Axiomes** | Aucun pour la spécification et les preuves du source bedrock2. Au plus l'extensionnalité fonctionnelle et propositionnelle pour les théorèmes sur le code RV32IM et leurs témoins |
| **Ce qui manque** | Le code des encodeurs et des analyseurs, un pilote, et tout lien avec un vrai processeur |

## Fonctionnement

<p align="center">
  <img alt="Fonctionnement d'aizelin-net : des champs sont encodés en une trame Ethernet II entière puis relus, prouvé dans les deux sens ; les rafales d'erreurs, un octet faux dans l'en-tête IPv4 et une somme UDP non nulle fausse sont refusés ; crc32, inet_sum et ip_ok sont prouvés jusqu'au code RV32IM, sous hypothèses explicites" src="docs/img/how-it-works.fr.svg" width="640">
</p>

Une trame est une liste d'octets, de l'adresse de destination à la FCS ; le préambule n'y est pas. L'analyseur rend les octets de bourrage reçus : aucun octet de la trame n'est perdu.

## Ce qui est prouvé

### Les trames

| Théorème | Énoncé |
|---|---|
| `dec_enc_frame` | analyser l'encodage d'une trame bien formée rend cette trame |
| `enc_dec_frame` | si l'analyseur accepte des octets, la trame rendue est bien formée et son encodage est exactement ces octets |
| `dec_enc_eth`, `dec_enc_arp`, `dec_enc_ip`, `dec_enc_udp`, et les quatre `enc_dec_…` | les deux mêmes sens pour chaque couche |
| `burst_refused` | dans une trame acceptée, une erreur non nulle contenue dans 32 bits consécutifs, FCS comprise, fait refuser la trame |
| `ip_byte_error_refused` | un en-tête IPv4 dont un octet est faux est refusé |
| `ip_wrong_field_refused` | un en-tête IPv4 dont le champ de somme n'est pas la valeur calculée est refusé |
| `udp_emitted_verifies` | une somme UDP émise par l'encodeur passe le contrôle du récepteur de la RFC 768, pseudo-en-tête compris |
| `udp_bad_sum_refused` | un segment UDP dont la somme non nulle est incorrecte est refusé |
| `udp_byte_error_refused` | dans un segment accepté et émis avec une somme, un octet changé est refusé, tant que le champ de somme reçu n'est pas nul |

### CRC-32 et somme de contrôle Internet

| Théorème | Énoncé |
|---|---|
| `crc32_poly` | le calcul bit à bit satisfait la définition par reste de polynômes (IEEE 802.3) |
| `crc_spec_unique` | cette définition détermine une seule valeur |
| `crc32_tab_correct` | le calcul par table de 256 entrées donne le même résultat |
| `burst_detected`, `single_bit_detected` | le contrôle de la FCS refuse toute rafale d'erreurs d'au plus 32 bits, dans une trame de même longueur ; un bit inversé en est un cas particulier |
| `byte_error_detected` | dans des octets acceptés par le contrôle du récepteur de la RFC 1071, changer un seul octet fait échouer ce contrôle |

La borne de 32 bits est exacte : `spec/Test.v` montre un motif de 33 bits non détecté. Le même fichier calcule la valeur de contrôle CRC-32("123456789") = 0xCBF43926, analyse et réémet une trame UDP et une trame ARP, et vérifie que des trames fautives sont refusées.

### Le code en bedrock2 et RV32IM

Les théorèmes RV32IM portent sur le binaire produit par le compilateur prouvé de bedrock2, sur la machine de riscv-coq.

| Fonction | Ce qu'elle rend | Théorème sur le source | Théorème RV32IM |
|---|---|---|---|
| `crc32(p, n)` | le CRC-32 des `n` octets situés en `p` | `crc32_ok` | `crc32_binary` |
| `inet_sum(p, n)` | la somme de contrôle Internet des `n` octets situés en `p`, pour `n` ≤ 131074 | `inet_sum_ok` | `inet_sum_binary` |
| `ip_ok(p)` | 1 si les 20 octets situés en `p` passent le contrôle de la RFC 1071, 0 sinon | `ip_ok_ok` | `ip_ok_binary` |

- `crc32` est un binaire à part : 224 octets, 13 mots de pile. `inet_sum` et `ip_ok` en partagent un : 332 octets, 16 mots de pile.
- Chaque théorème RV32IM dit que l'appel revient à l'appelant après un nombre fini de pas, le résultat dans `a0` ; la mémoire hors pile et le journal d'entrées-sorties sont inchangés ; seuls des registres à la charge de l'appelant sont modifiés. L'état final permet un autre appel (`recall_loaded`, `recall_net_loaded`).
- Les hypothèses sont satisfaisables : `proofs/Crc32E2EWitness.v` et `proofs/ChecksumWitness.v` construisent des états initiaux concrets, leur appliquent les théorèmes et exécutent aussi le binaire par calcul, deux appels de suite compris. Avec un code non exécutable, le premier pas échoue.
- Des versions faussées du source sont refusées par les preuves du source : sept pour la somme de contrôle (`scripts/mutants.sh`), treize pour le CRC-32 (`scripts/mutants-crc.sh`).

Détails, conventions et bornes exactes : [docs/cadrage.md](docs/cadrage.md).

## Ce qui est supposé

Les théorèmes sur les trames n'ont que les prémisses qu'ils énoncent : des champs bien formés pour l'encodage, une trame de même longueur pour la détection d'erreurs. Les théorèmes sur le code RV32IM supposent aussi, sans le prouver :

- le code est en mémoire, exécutable, à une adresse multiple de 4, avec `pc` à l'entrée de la fonction et `nextPc` = `pc` + 4 ;
- l'adresse de retour est multiple de 4, les registres `x1` à `x31` sont définis et la trace de fuite est présente dans l'état initial ;
- la pile a au moins la taille donnée ci-dessus, une taille multiple de 4, et `sp` est à son sommet ;
- le tampon, le code et la pile sont disjoints.

Ce à quoi il faut faire confiance : le noyau de Rocq, la sémantique de riscv-coq (mémoire plate, ni niveaux de privilège ni interruptions dans ces énoncés), les énoncés eux-mêmes et les deux axiomes d'extensionnalité.

## Ce qui n'est pas prouvé

- **Pas de code pour les encodeurs et les analyseurs** : ils ne s'exécutent que dans Rocq. L'écriture et le contrôle de la FCS n'existent pas non plus en code.
- **Aucun lien avec un processeur ou un noyau** : le chargement du code, les instructions de l'appelant et le matériel réel ne sont pas couverts.
- **`ip_ok` ne contrôle que la somme**, pas la version, la longueur d'en-tête ni la longueur totale. Elle ne vaut que pour un en-tête sans options (`IHL` = 5). Elle accepte aussi le champ 0xFFFF quand la valeur calculée est 0, ce que l'analyseur spécifié refuse (`ip_strict_vs_rfc`).
- **Une somme UDP nulle veut dire « pas de somme »** (permis par la RFC 768) : des données modifiées sont alors acceptées si la FCS est recalculée. `spec/Test.v` montre une telle trame.
- **Un CRC ou une somme de contrôle ne protège pas d'un attaquant.** Les erreurs plus étendues que 32 bits, ou qui changent la longueur de la trame, ne sont pas traitées.
- **Non pris en charge** : VLAN, trames 802.3 à champ de longueur, trames géantes, options et fragments IPv4, IPv6, ICMP, TCP, table ARP, routage, filtrage d'adresses, PHY, DMA, interruptions.
- **Rien n'est dit de la durée** : ni vitesse, ni temps constant.

## Compilation

Spécification, avec Rocq 9.2, sa bibliothèque standard, `python3` et `bash`, sous Linux ou WSL :

```sh
git clone https://github.com/aizelin/aizelin-net.git
cd aizelin-net
bash scripts/build.sh
```

Le script échoue sur une preuve admise, un axiome ou un théorème annoncé absent.

Code et binaire, avec `rsync`, `flock` et un [bedrock2](https://github.com/mit-plv/bedrock2) construit, compilateur compris :

```sh
DEPS=<bedrock2 construit> bash scripts/build-impl.sh
DEPS=<bedrock2 construit> bash scripts/mutants.sh
DEPS=<bedrock2 construit> bash scripts/mutants-crc.sh
```

Révision essayée : bedrock2 `f3d6551`, avec les correctifs bedrock2 0001 à 0009 et les correctifs riscv-coq d'[aizelin](https://github.com/aizelin/aizelin/tree/main/patches). Un bedrock2 sans correctif n'a pas été essayé.

| Chemin | Contenu |
|---|---|
| `spec/Bytes.v`, `Crc32.v`, `Checksum.v` | octets et bits, CRC-32, somme de contrôle Internet |
| `spec/Frames.v`, `Stack.v` | couches UDP, IPv4, ARP et Ethernet II, puis la trame entière |
| `spec/Test.v` | exemples calculés, trames fautives, limites |
| `src/` | code bedrock2 : `ChecksumCode.v`, `Crc32Code.v` |
| `proofs/` | preuves du source, théorèmes RV32IM, témoins |
| `scripts/` | compilations, contrôles des sources et des axiomes, versions faussées |

## Contribuer, citer

Une hypothèse oubliée, une phrase plus forte que la preuve ? Ouvrez une [issue](https://github.com/aizelin/aizelin-net/issues/new/choose), en français ou en anglais. Pour citer ce travail : [CITATION.cff](CITATION.cff).

## Projets liés

Fait partie d'[Aizelin](https://github.com/aizelin/aizelin), un ordinateur RISC-V formellement vérifié. Le code s'appuie sur [bedrock2](https://github.com/mit-plv/bedrock2) et [riscv-coq](https://github.com/mit-plv/riscv-coq).

## Licence

[Apache License 2.0](LICENSE) : usage libre, y compris commercial ; licence de brevets comprise. Voir [NOTICE](NOTICE).
