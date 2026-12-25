(** CRC-32 d'Ethernet (IEEE 802.3) en bedrock2, bit à bit ; modèle : [crc32] de spec/Crc32.v.
    [crc32(p, n)] lit les [n] octets à partir de [p], un par un, sans table en mémoire ni branchement sur les données.
    Aucune écriture mémoire.  [i] est mis à zéro d'abord : les mêmes variables existent à chaque test de la boucle. *)
Require Import bedrock2.NotationsCustomEntry coqutil.Macros.WithBaseName.
Import Syntax BinInt String List.ListNotations.
Local Open Scope string_scope. Local Open Scope Z_scope. Local Open Scope list_scope.

Definition crc32 := func! (p, n) ~> r {
  c = $0xFFFFFFFF;
  i = $0;
  while n {
    c = c ^ load1(p);
    i = $8;
    while i {
      c = (c >> $1) ^ ($0xEDB88320 & ($0 - (c & $1)));
      i = i - $1
    };
    p = p + $1;
    n = n - $1
  };
  r = c ^ $0xFFFFFFFF
}.
