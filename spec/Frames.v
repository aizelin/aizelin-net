(* Ethernet II, ARP (Ethernet/IPv4), IPv4 sans options ni fragments, UDP : encodeurs, analyseurs stricts,
   et théorèmes aller-retour dans les deux sens.  Les analyseurs ARP et IPv4 rendent aussi les octets restants. *)
From Stdlib Require Import ZArith NArith List Lia Bool ZifyBool ZifyNat ZifyN.
From Stdlib Require Import PeanoNat.
From AizelinNet Require Import Bytes Crc32 Checksum.
Import ListNotations.
Open Scope N_scope.
Ltac Zify.zify_post_hook ::= Z.to_euclidean_division_equations.

(* ------- lecture séquentielle ------- *)
Definition take (n : nat) (l : list byte) : option (list byte * list byte) :=
  if (n <=? length l)%nat then Some (firstn n l, skipn n l) else None.
Definition get (n : nat) (l : list byte) : option (N * list byte) :=
  match take n l with Some (a, r) => Some (unbe a, r) | None => None end.
Definition guard (b : bool) : option unit := if b then Some tt else None.
Notation "'let*' p := a 'in' b" := (match a with Some p => b | None => None end)
  (at level 200, p pattern, a at level 100, b at level 200).

Lemma take_app a r n : length a = n -> take n (a ++ r) = Some (a, r).
Proof.
  intros <-. unfold take. rewrite length_app. replace (_ <=? _)%nat with true by lia.
  now rewrite firstn_app, firstn_all, skipn_app, skipn_all, Nat.sub_diag, app_nil_r.
Qed.
Lemma take_inv n l a r : take n l = Some (a, r) -> l = a ++ r /\ length a = n.
Proof.
  unfold take. destruct (Nat.leb_spec n (length l)); [|discriminate]. intros [= <- <-].
  split; [symmetry; apply firstn_skipn|]. rewrite length_firstn. lia.
Qed.
Lemma get_be n x r : x < 256 ^ N.of_nat n -> get n (be n x ++ r) = Some (x, r).
Proof. intros H. unfold get. rewrite take_app by apply be_length. now rewrite unbe_be. Qed.
Lemma get_inv n l x r : get n l = Some (x, r) -> l = be n x ++ r /\ x < 256 ^ N.of_nat n.
Proof.
  unfold get. destruct (take n l) as [[a s]|] eqn:E; [|discriminate]. intros [= <- <-].
  apply take_inv in E as [-> <-]. rewrite be_unbe. split; [reflexivity|apply unbe_lt].
Qed.
Lemma guard_true b : b = true -> guard b = Some tt.
Proof. now intros ->. Qed.
Lemma guard_inv b u : guard b = Some u -> b = true.
Proof. now destruct b. Qed.

(* inverse un analyseur : une égalité et une borne par champ lu *)
Ltac inv_parse H :=
  repeat match type of H with
  | match get ?n ?l with _ => _ end = Some _ =>
      let E := fresh "E" in let B := fresh "B" in
      destruct (get n l) as [[? ?]|] eqn:E; [|discriminate H]; apply get_inv in E as [E B];
      cbn in B; subst l
  | match take ?n ?l with _ => _ end = Some _ =>
      let E := fresh "E" in let B := fresh "B" in
      destruct (take n l) as [[? ?]|] eqn:E; [|discriminate H]; apply take_inv in E as [E B]; subst l
  | match guard ?b with _ => _ end = Some _ =>
      let E := fresh "G" in destruct (guard b) as [[]|] eqn:E; [|discriminate H]; apply guard_inv in E
  end.
Ltac run_parse :=
  repeat first [ rewrite get_be by (change (256 ^ N.of_nat 2) with 65536; lia) | rewrite get_be by (cbn -[len N.add N.mul]; lia) | rewrite guard_true by lia ].

(* ------- UDP ------- *)
(* [ucs] : la somme est calculée ; sinon le champ vaut 0 (RFC 768 : somme absente) *)
Record udp := { sport : N; dport : N; ucs : bool; data : list byte }.
Definition wf_udp (u : udp) : Prop := sport u < 65536 /\ dport u < 65536 /\ 8 + len (data u) < 65536.

Definition udp_hdr (u : udp) (c : N) : list byte :=
  be 2 (sport u) ++ be 2 (dport u) ++ be 2 (8 + len (data u)) ++ be 2 c.
Definition pseudo (s d n : N) : list byte := be 4 s ++ be 4 d ++ be 2 17 ++ be 2 n.
(* un résultat nul est émis 0xFFFF *)
Definition udp_sum (s d : N) (u : udp) : N :=
  let c := cksum (pseudo s d (8 + len (data u)) ++ udp_hdr u 0 ++ data u) in if c =? 0 then 65535 else c.
Definition enc_udp (s d : N) (u : udp) : list byte :=
  udp_hdr u (if ucs u then udp_sum s d u else 0) ++ data u.
Definition dec_udp (s d : N) (l : list byte) : option udp :=
  let* (sp, l) := get 2 l in
  let* (dp, l) := get 2 l in
  let* (n, l) := get 2 l in
  let* (c, l) := get 2 l in
  let* _ := guard (n =? 8 + len l) in
  let u := {| sport := sp; dport := dp; ucs := negb (c =? 0); data := l |} in
  let* _ := guard ((c =? 0) || (c =? udp_sum s d u)) in
  Some u.

Lemma udp_sum_range s d u : 0 < udp_sum s d u < 65536.
Proof. unfold udp_sum, cksum. cbv zeta. generalize (wsum (pseudo s d (8 + len (data u)) ++ udp_hdr u 0 ++ data u)). intros w. destruct (N.eqb_spec (65535 - w) 0); lia. Qed.

Theorem dec_enc_udp s d u : wf_udp u -> dec_udp s d (enc_udp s d u) = Some u.
Proof.
  destruct u as [sp dp cs da]. intros (A & B & C). cbn [sport dport data] in *.
  pose proof (udp_sum_range s d (Build_udp sp dp cs da)) as R.
  unfold dec_udp, enc_udp, udp_hdr. cbn [sport dport ucs data]. rewrite <- !app_assoc.
  set (v := udp_sum s d _) in *. set (c := if cs then v else 0).
  assert (Hc : c < 65536) by (unfold c; destruct cs; lia). run_parse.
  replace (negb (c =? 0)) with cs by (unfold c; destruct cs; lia). fold v.
  first [reflexivity | rewrite guard_true; [reflexivity|unfold c; destruct cs; lia]].
Qed.
Theorem enc_dec_udp s d l u : dec_udp s d l = Some u -> wf_udp u /\ enc_udp s d u = l.
Proof.
  unfold dec_udp. intros H. inv_parse H. injection H as <-. apply N.eqb_eq in G.
  split; [unfold wf_udp; cbn [sport dport data]; lia|].
  unfold enc_udp, udp_hdr. cbn [sport dport ucs data]. rewrite <- !app_assoc, <- G.
  match goal with |- context [be 2 (if ?b then ?v else 0)] => assert (Hv : (if b then v else 0) = n2) end.
  { destruct (N.eqb_spec n2 0); cbn [negb orb] in *; [now subst|]. apply N.eqb_eq in G0. now rewrite <- G0. }
  now rewrite Hv.
Qed.

(* ------- somme UDP au sens de la RFC 768 ------- *)
(* champ de somme tel qu'il est reçu : octets 6 et 7 du segment *)
Definition udp_field (l : list byte) : N := unbe (firstn 2 (skipn 6 l)).

Lemma udp_covered s d u c :
  pseudo s d (8 + len (data u)) ++ udp_hdr u c ++ data u
  = (pseudo s d (8 + len (data u)) ++ be 2 (sport u) ++ be 2 (dport u) ++ be 2 (8 + len (data u)))
    ++ be 2 c ++ data u.
Proof. unfold udp_hdr. now rewrite <- !app_assoc. Qed.

(* pour un champ non nul, le contrôle du récepteur de la RFC n'accepte que la valeur calculée *)
Theorem udp_strict_vs_rfc s d u c : 0 < c < 65536 ->
  rfc_ok (pseudo s d (8 + len (data u)) ++ udp_hdr u c ++ data u) = true <-> c = udp_sum s d u.
Proof.
  intros Hc. unfold udp_sum. cbv zeta. rewrite !udp_covered.
  set (a := _ ++ be 2 (sport u) ++ _).
  assert (Ev : Nat.Even (length a)).
  { unfold a, pseudo. rewrite !length_app, !be_length. now exists 9%nat. }
  assert (Nz : psum (a ++ be 2 0 ++ data u) <> 0).
  { unfold a, pseudo. rewrite <- !app_assoc, (app_assoc (be 4 s)).
    rewrite psum_app by (rewrite length_app, !be_length; now exists 4%nat).
    rewrite psum_be2 by lia. lia. }
  rewrite (cksum_verifies a (data u) c Ev (proj2 Hc) Nz).
  destruct (N.eqb_spec (cksum (a ++ be 2 0 ++ data u)) 0); lia.
Qed.

(* la somme calculée n'est jamais nulle (zéro est émis 0xFFFF) et passe le contrôle, pseudo-en-tête compris *)
Theorem udp_sum_verifies s d u :
  0 < udp_sum s d u < 65536
  /\ rfc_ok (pseudo s d (8 + len (data u)) ++ udp_hdr u (udp_sum s d u) ++ data u) = true.
Proof.
  pose proof (udp_sum_range s d u) as R. split; [exact R|]. now apply udp_strict_vs_rfc.
Qed.
Lemma enc_udp_len s d u : len (enc_udp s d u) = 8 + len (data u).
Proof. unfold len, enc_udp, udp_hdr. rewrite !length_app, !be_length. lia. Qed.
Theorem udp_emitted_verifies s d u : ucs u = true ->
  rfc_ok (pseudo s d (len (enc_udp s d u)) ++ enc_udp s d u) = true.
Proof. intros H. rewrite enc_udp_len. unfold enc_udp. rewrite H. apply udp_sum_verifies. Qed.

Lemma udp_field_enc s d u : udp_field (enc_udp s d u) = if ucs u then udp_sum s d u else 0.
Proof.
  unfold udp_field, enc_udp, udp_hdr. set (c := if ucs u then _ else 0).
  assert (Hc : c < 65536) by (unfold c; pose proof (udp_sum_range s d u); destruct (ucs u); lia).
  clearbody c. rewrite <- !app_assoc. cbn [be le rev app skipn firstn].
  change [nb (c / 256); nb c] with (be 2 c). now apply unbe_be.
Qed.

(* un champ non nul dont la somme est fausse est refusé ; un champ nul (somme absente) n'est pas contrôlé *)
Theorem udp_bad_sum_refused s d l :
  udp_field l <> 0 -> rfc_ok (pseudo s d (len l) ++ l) = false -> dec_udp s d l = None.
Proof.
  intros Hf Hr. destruct (dec_udp s d l) as [u|] eqn:E; [exfalso|reflexivity].
  apply enc_dec_udp in E as [_ <-]. rewrite udp_field_enc in Hf.
  destruct (ucs u) eqn:C; [|congruence]. rewrite udp_emitted_verifies in Hr by exact C. discriminate.
Qed.
(* un octet changé dans un segment à somme calculée est refusé, sauf s'il annule le champ de somme *)
Theorem udp_byte_error_refused s d a b x x' u :
  dec_udp s d (a ++ x :: b) = Some u -> ucs u = true -> x <> x' -> udp_field (a ++ x' :: b) <> 0 ->
  dec_udp s d (a ++ x' :: b) = None.
Proof.
  intros H C Hx Hf. apply udp_bad_sum_refused; [exact Hf|].
  apply enc_dec_udp in H as [_ H]. pose proof (udp_emitted_verifies s d u C) as V. rewrite H in V.
  replace (len (a ++ x' :: b)) with (len (a ++ x :: b)) by (unfold len; now rewrite !length_app).
  rewrite app_assoc in *. exact (byte_error_detected _ _ _ _ Hx V).
Qed.

(* ------- IPv4 sans options ------- *)
Record ip := { tos : N; ident : N; df : bool; ttl : N; proto : N; src : N; dst : N }.
Definition wf_ip (h : ip) (p : list byte) : Prop :=
  tos h < 256 /\ ident h < 65536 /\ ttl h < 256 /\ proto h < 256 /\ src h < 2 ^ 32 /\ dst h < 2 ^ 32
  /\ 20 + len p < 65536.

Definition ip_pre (h : ip) (n : N) : list byte :=
  be 1 0x45 ++ be 1 (tos h) ++ be 2 n ++ be 2 (ident h) ++ be 2 (if df h then 0x4000 else 0)
  ++ be 1 (ttl h) ++ be 1 (proto h).
Definition ip_post (h : ip) : list byte := be 4 (src h) ++ be 4 (dst h).
Definition ip_hdr (h : ip) (n c : N) : list byte := ip_pre h n ++ be 2 c ++ ip_post h.
Definition ip_sum (h : ip) (n : N) : N := cksum (ip_hdr h n 0).
Definition enc_ip (h : ip) (p : list byte) : list byte := ip_hdr h (20 + len p) (ip_sum h (20 + len p)) ++ p.
(* rend l'en-tête, la charge et le reste (le bourrage de la couche du dessous) *)
Definition dec_ip (l : list byte) : option (ip * list byte * list byte) :=
  let* (v, l) := get 1 l in
  let* _ := guard (v =? 0x45) in
  let* (t, l) := get 1 l in
  let* (n, l) := get 2 l in
  let* (i, l) := get 2 l in
  let* (f, l) := get 2 l in
  let* _ := guard ((f =? 0) || (f =? 0x4000)) in
  let* (tl, l) := get 1 l in
  let* (pr, l) := get 1 l in
  let* (c, l) := get 2 l in
  let* (s, l) := get 4 l in
  let* (d, l) := get 4 l in
  let h := {| tos := t; ident := i; df := f =? 0x4000; ttl := tl; proto := pr; src := s; dst := d |} in
  let* _ := guard (c =? ip_sum h n) in
  let* _ := guard (20 <=? n) in
  let* (p, l) := take (N.to_nat (n - 20)) l in
  Some (h, p, l).

Lemma ip_sum_lt h n : ip_sum h n < 65536.
Proof. unfold ip_sum, cksum. lia. Qed.

Theorem dec_enc_ip h p r : wf_ip h p -> dec_ip (enc_ip h p ++ r) = Some (h, p, r).
Proof.
  destruct h as [t i f tl pr s d]. unfold wf_ip. cbn [tos ident ttl proto src dst]. intros W.
  pose proof (ip_sum_lt (Build_ip t i f tl pr s d) (20 + len p)) as R.
  unfold dec_ip, enc_ip. set (c := ip_sum _ _) in *. unfold ip_hdr, ip_pre, ip_post.
  cbn [tos ident df ttl proto src dst]. rewrite <- !app_assoc.
  assert (Hf : (if f then 0x4000 else 0) < 65536) by (destruct f; lia).
  run_parse. rewrite guard_true by (destruct f; reflexivity). run_parse.
  replace ((if f then 0x4000 else 0) =? 0x4000) with f by (destruct f; reflexivity). fold c.
  try (rewrite N.eqb_refl; cbn [guard]). run_parse. try (rewrite take_app by (unfold len; lia)). reflexivity.
Qed.
Theorem enc_dec_ip l h p r : dec_ip l = Some (h, p, r) -> wf_ip h p /\ l = enc_ip h p ++ r.
Proof.
  unfold dec_ip. intros H. inv_parse H. injection H as <- <- <-.
  repeat match goal with X : (_ =? _) = true |- _ => apply N.eqb_eq in X end.
  match goal with X : length ?p = N.to_nat (?n - 20) |- _ => assert (Hn : n = 20 + len p) by (unfold len; lia) end.
  split; [unfold wf_ip; cbn [tos ident ttl proto src dst]; lia|].
  unfold enc_ip. rewrite <- Hn.
  match goal with X : ?c = ip_sum _ _ |- _ => rewrite <- X end.
  unfold ip_hdr, ip_pre, ip_post. cbn [tos ident df ttl proto src dst]. rewrite <- !app_assoc.
  match goal with X : (?f =? 0) || (?f =? 0x4000) = true |- _ =>
    replace (if f =? 0x4000 then 0x4000 else 0) with f by (destruct (N.eqb_spec f 0x4000); lia) end.
  match goal with X : ?v = 0x45 |- _ => now rewrite X end.
Qed.

(* l'en-tête émis passe le contrôle de la RFC ; tout autre champ de somme est refusé *)
Lemma ip_pre_length h n : length (ip_pre h n) = 10%nat.
Proof. unfold ip_pre. now rewrite !length_app, !be_length. Qed.
Lemma ip_pre_even h n : Nat.Even (length (ip_pre h n)).
Proof. rewrite ip_pre_length. now exists 5%nat. Qed.
Lemma ip_hdr_length h n c : length (ip_hdr h n c) = 20%nat.
Proof. unfold ip_hdr, ip_post. now rewrite !length_app, ip_pre_length, !be_length. Qed.
Lemma ip_nonzero h n : psum (ip_hdr h n 0) <> 0.
Proof.
  unfold ip_hdr, ip_pre. rewrite <- !app_assoc. cbn [be le rev app psum]. rewrite !bn_nb.
  change (69 mod 256) with 69. apply N.neq_0_lt_0. do 2 apply N.add_pos_l. reflexivity.
Qed.
(* le contrôle strict est celui de la RFC, moins le zéro négatif (0xFFFF émis pour 0) *)
Theorem ip_strict_vs_rfc h n c : c < 65536 ->
  rfc_ok (ip_hdr h n c) = true <-> c = ip_sum h n \/ (c = 65535 /\ ip_sum h n = 0).
Proof. intros H. apply cksum_verifies; [apply ip_pre_even|exact H|apply ip_nonzero]. Qed.
Theorem ip_hdr_verifies h n : rfc_ok (ip_hdr h n (ip_sum h n)) = true.
Proof. apply ip_strict_vs_rfc; [apply ip_sum_lt|now left]. Qed.

Lemma app_inj_len {A} (a b c d : list A) : length a = length c -> a ++ b = c ++ d -> a = c /\ b = d.
Proof.
  revert c; induction a as [|x a IH]; intros [|y c] L E; try discriminate; [now split|].
  injection E as -> E. injection L as L. destruct (IH _ L E) as [-> ->]. now split.
Qed.
Lemma firstn_len {A} n (a b : list A) : length a = n -> firstn n (a ++ b) = a.
Proof. intros <-. now rewrite firstn_app, firstn_all, Nat.sub_diag, app_nil_r. Qed.
Lemma dec_ip_rfc l h p r : dec_ip l = Some (h, p, r) -> rfc_ok (firstn 20 l) = true.
Proof.
  intros H. apply enc_dec_ip in H as [_ ->]. unfold enc_ip. rewrite <- app_assoc.
  rewrite firstn_len by apply ip_hdr_length. apply ip_hdr_verifies.
Qed.
(* tout paquet dont la somme d'en-tête est fausse est refusé *)
Theorem ip_bad_sum_refused l : rfc_ok (firstn 20 l) = false -> dec_ip l = None.
Proof. intros H. destruct (dec_ip l) as [[[h p] r]|] eqn:E; [|reflexivity]. apply dec_ip_rfc in E. congruence. Qed.
Theorem ip_wrong_field_refused h n c r : c < 65536 -> c <> ip_sum h n -> dec_ip (ip_hdr h n c ++ r) = None.
Proof.
  intros Hc N. destruct (dec_ip _) as [[[h' p'] r']|] eqn:E; [exfalso|reflexivity].
  apply enc_dec_ip in E as [_ E]. unfold enc_ip in E. rewrite <- app_assoc in E.
  apply app_inj_len in E as [E _]; [|now rewrite !ip_hdr_length].
  unfold ip_hdr in E. apply app_inj_len in E as [E1 E]; [|now rewrite !ip_pre_length].
  apply app_inj_len in E as [E2 E3]; [|now rewrite !be_length].
  assert (S : ip_sum h' (20 + len p') = ip_sum h n) by (unfold ip_sum, ip_hdr; now rewrite E1, E3).
  pose proof (ip_sum_lt h' (20 + len p')) as L.
  apply (f_equal unbe) in E2. rewrite !unbe_be in E2 by assumption. congruence.
Qed.
(* un octet faux n'importe où dans l'en-tête est refusé *)
Theorem ip_byte_error_refused h n a b x x' r :
  ip_hdr h n (ip_sum h n) = a ++ x :: b -> x <> x' -> dec_ip ((a ++ x' :: b) ++ r) = None.
Proof.
  intros E Hx. apply ip_bad_sum_refused. rewrite firstn_len.
  - apply (byte_error_detected a b x x' Hx). rewrite <- E. apply ip_hdr_verifies.
  - rewrite <- (ip_hdr_length h n (ip_sum h n)), E, !length_app. reflexivity.
Qed.

(* ------- ARP pour IPv4 sur Ethernet ------- *)
Record arp := { reply : bool; sha : N; spa : N; tha : N; tpa : N }.
Definition wf_arp (a : arp) : Prop := sha a < 2 ^ 48 /\ spa a < 2 ^ 32 /\ tha a < 2 ^ 48 /\ tpa a < 2 ^ 32.
Definition arp_magic : N := 0x0001080006040000.   (* Ethernet, IPv4, tailles 6 et 4, opération à ajouter *)
Definition enc_arp (a : arp) : list byte :=
  be 8 (if reply a then arp_magic + 2 else arp_magic + 1)
  ++ be 6 (sha a) ++ be 4 (spa a) ++ be 6 (tha a) ++ be 4 (tpa a).
Definition dec_arp (l : list byte) : option (arp * list byte) :=
  let* (m, l) := get 8 l in
  let* _ := guard ((m =? arp_magic + 1) || (m =? arp_magic + 2)) in
  let* (sh, l) := get 6 l in
  let* (sp, l) := get 4 l in
  let* (th, l) := get 6 l in
  let* (tp, l) := get 4 l in
  Some ({| reply := m =? arp_magic + 2; sha := sh; spa := sp; tha := th; tpa := tp |}, l).

Theorem dec_enc_arp a r : wf_arp a -> dec_arp (enc_arp a ++ r) = Some (a, r).
Proof.
  destruct a as [o sh sp th tp]. unfold wf_arp. cbn [sha spa tha tpa]. intros W.
  unfold dec_arp, enc_arp. cbn [reply sha spa tha tpa]. rewrite <- !app_assoc.
  rewrite get_be by (destruct o; reflexivity). rewrite guard_true by (destruct o; reflexivity).
  run_parse. now destruct o.
Qed.
Theorem enc_dec_arp l a r : dec_arp l = Some (a, r) -> wf_arp a /\ l = enc_arp a ++ r.
Proof.
  unfold dec_arp. intros H. inv_parse H. injection H as <- <-.
  split; [unfold wf_arp; cbn [sha spa tha tpa]; lia|].
  unfold enc_arp. cbn [reply sha spa tha tpa]. rewrite <- !app_assoc.
  apply orb_true_iff in G as [G|G]; apply N.eqb_eq in G; rewrite G; reflexivity.
Qed.

(* ------- Ethernet II, somme de contrôle de trame comprise ------- *)
Record eth := { mdst : N; msrc : N; etype : N; body : list byte }.
(* la charge compte le bourrage : 46 à 1500 octets *)
Definition wf_eth (e : eth) : Prop :=
  mdst e < 2 ^ 48 /\ msrc e < 2 ^ 48 /\ 1536 <= etype e < 65536 /\ (46 <= length (body e) <= 1500)%nat.
Definition enc_eth (e : eth) : list byte :=
  add_fcs (be 6 (mdst e) ++ be 6 (msrc e) ++ be 2 (etype e) ++ body e).
Definition dec_eth (f : list byte) : option eth :=
  let* _ := guard (fcs_ok f) in
  let* (d, l) := get 6 (firstn (length f - 4) f) in
  let* (s, l) := get 6 l in
  let* (t, l) := get 2 l in
  let* _ := guard ((1536 <=? t) && (46 <=? length l)%nat && (length l <=? 1500)%nat) in
  Some {| mdst := d; msrc := s; etype := t; body := l |}.

Lemma add_fcs_firstn l : firstn (length (add_fcs l) - 4) (add_fcs l) = l.
Proof. unfold add_fcs. apply firstn_len. rewrite length_app, le_length. lia. Qed.
Lemma fcs_ok_inv f : fcs_ok f = true -> f = add_fcs (firstn (length f - 4) f).
Proof.
  unfold fcs_ok, add_fcs. rewrite andb_true_iff, Nat.leb_le, N.eqb_eq. intros [H <-].
  pose proof (le_unle (skipn (length f - 4) f)) as U.
  assert (L : length (skipn (length f - 4) f) = 4%nat) by (rewrite length_skipn; lia).
  rewrite L in U. rewrite U. symmetry. apply firstn_skipn.
Qed.

Theorem dec_enc_eth e : wf_eth e -> dec_eth (enc_eth e) = Some e.
Proof.
  destruct e as [d s t b]. unfold wf_eth. cbn [mdst msrc etype body]. intros W.
  unfold dec_eth, enc_eth. cbn [mdst msrc etype body]. rewrite fcs_ok_add, add_fcs_firstn. cbn [guard].
  run_parse. reflexivity.
Qed.
Theorem enc_dec_eth f e : dec_eth f = Some e -> wf_eth e /\ enc_eth e = f.
Proof.
  unfold dec_eth. intros H. destruct (fcs_ok f) eqn:F; [|discriminate]. cbn [guard] in H.
  apply fcs_ok_inv in F. set (l := firstn _ f) in *. clearbody l. subst f.
  inv_parse H. injection H as <-.
  split; [unfold wf_eth; cbn [mdst msrc etype body]; lia|reflexivity].
Qed.
