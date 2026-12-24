(** Somme de contrôle Internet (RFC 1071) en bedrock2 ; modèle : [cksum] et [rfc_ok] de spec/Checksum.v.
    [inet_sum p n] lit les [n] octets à partir de [p] (un par un : mots de 16 bits dans l'ordre du réseau, sans contrainte
    d'alignement), accumule sur 32 bits, replie deux fois les retenues et rend le complément.  [ip_ok p] : contrôle de la
    somme d'un en-tête IPv4 de 20 octets (la somme seulement).  Aucune écriture mémoire. *)
Require Import bedrock2.NotationsCustomEntry coqutil.Macros.WithBaseName.
Import Syntax BinInt String List.ListNotations.
Local Open Scope string_scope. Local Open Scope Z_scope. Local Open Scope list_scope.

Definition inet_sum := func! (p, n) ~> r {
  s = $0;
  while ($1 < n) {
    s = s + ((load1(p) << $8) + load1(p + $1));
    p = p + $2;
    n = n - $2
  };
  if n { s = s + (load1(p) << $8) };
  s = (s & $65535) + (s >> $16);
  s = (s & $65535) + (s >> $16);
  r = $65535 - s
}.

Definition ip_ok := func! (p) ~> ok {
  unpack! c = inet_sum(p, $20);
  ok = c == $0
}.
