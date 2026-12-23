(* CRC-32 d'Ethernet (IEEE 802.3) : définition par reste de polynômes sur GF(2), calcul bit à bit, calcul par table,
   et détection des rafales d'au plus 32 bits. *)
From Stdlib Require Import NArith List Lia Bool.
From Stdlib Require Import PeanoNat.
From AizelinNet Require Import Bytes.
Import ListNotations.
Open Scope N_scope.

(* ------- polynômes sur GF(2) : le bit i d'un N est le coefficient de X^i ; l'addition est N.lxor ------- *)
Fixpoint pmulp (q : positive) (g : N) : N :=
  match q with
  | xH => g
  | xO q => 2 * pmulp q g
  | xI q => N.lxor g (2 * pmulp q g)
  end.
Definition pmul (q g : N) : N := match q with N0 => 0 | Npos p => pmulp p g end.

(* G = X^32+X^26+X^23+X^22+X^16+X^12+X^11+X^10+X^8+X^7+X^5+X^4+X^2+X+1 *)
Definition G : N := 0x104C11DB7.
Definition ones : N := 0xFFFFFFFF.

(* [r] est le reste de [a] modulo G *)
Definition is_rem (a r : N) : Prop := r < 2 ^ 32 /\ exists q, a = N.lxor (pmul q G) r.

(* message : le premier bit émis est le coefficient de plus haut degré *)
Definition msg (m : list bool) : N := fold_left (fun a b => N.lxor (2 * a) (N.b2n b)) m 0.
(* X^32 M(X), les 32 premiers bits complémentés : ajouter X^n (X^31 + ... + 1) *)
Definition dividend (m : list bool) : N := N.lxor (2 ^ 32 * msg m) (2 ^ N.of_nat (length m) * ones).

(* renversement de n bits : le coefficient de X^31 est émis en premier, donc bit 0 de la valeur usuelle *)
Fixpoint revb (n : nat) (x : N) : N :=
  match n with O => 0 | S n => N.lxor (N.b2n (N.odd x) * 2 ^ N.of_nat n) (revb n (N.div2 x)) end.

(* définition de référence : complément du reste, lu à l'envers *)
Definition crc_spec (m : list bool) (c : N) : Prop :=
  exists r, is_rem (dividend m) r /\ c = revb 32 (N.lxor r ones).

(* ------- calculs ------- *)
Definition P : N := 0xEDB88320.
Definition step0 (x : N) : N := N.lxor (N.div2 x) (if N.odd x then P else 0).
Fixpoint steps (n : nat) (x : N) : N := match n with O => x | S n => steps n (step0 x) end.
Definition stepb (x : N) (b : bool) : N := step0 (N.lxor x (N.b2n b)).
Definition run (x : N) (l : list bool) : N := fold_left stepb l x.
Definition crc32 (l : list byte) : N := N.lxor (run ones (bits l)) ones.

Definition table : list N := Eval vm_compute in map (fun i => steps 8 (N.of_nat i)) (seq 0 256).
Definition stept (x : N) (b : byte) : N :=
  N.lxor (nth (N.to_nat (N.lxor x (bn b) mod 256)) table 0) (N.lxor x (bn b) / 256).
Definition crc32_tab (l : list byte) : N := N.lxor (fold_left stept l ones) ones.

(* ------- algèbre de lxor ------- *)
Lemma lxor_double a b : 2 * N.lxor a b = N.lxor (2 * a) (2 * b).
Proof. destruct a, b; reflexivity. Qed.
Lemma lxor_pow2 k a b : 2 ^ k * N.lxor a b = N.lxor (2 ^ k * a) (2 ^ k * b).
Proof. rewrite !(N.mul_comm (2 ^ k)), <- !N.shiftl_mul_pow2. apply N.shiftl_lxor. Qed.
Lemma div2_lxor a b : N.div2 (N.lxor a b) = N.lxor (N.div2 a) (N.div2 b).
Proof. rewrite !N.div2_spec. apply N.shiftr_lxor. Qed.
Lemma odd_lxor a b : N.odd (N.lxor a b) = xorb (N.odd a) (N.odd b).
Proof. rewrite <- !N.bit0_odd. apply N.lxor_spec. Qed.
Lemma odd_2 a : N.odd (2 * a) = false.
Proof. now destruct a. Qed.
Lemma div2_2 a : N.div2 (2 * a) = a.
Proof. now destruct a. Qed.
Lemma lxor_b2n_2 b u : N.lxor (N.b2n b) (2 * u) = N.b2n b + 2 * u.
Proof. destruct b, u; reflexivity. Qed.
Lemma lxor_swap a b c d : N.lxor (N.lxor a b) (N.lxor c d) = N.lxor (N.lxor a c) (N.lxor b d).
Proof. rewrite !N.lxor_assoc. f_equal. rewrite <- !N.lxor_assoc. f_equal. apply N.lxor_comm. Qed.
Lemma lt_shiftr a n : a < 2 ^ n <-> N.shiftr a n = 0.
Proof. rewrite N.shiftr_div_pow2. symmetry. apply N.div_small_iff. apply N.pow_nonzero. lia. Qed.
Lemma lxor_lt a b n : a < 2 ^ n -> b < 2 ^ n -> N.lxor a b < 2 ^ n.
Proof. rewrite !lt_shiftr, N.shiftr_lxor. now intros -> ->. Qed.
Lemma lxor_cancel a b : N.lxor (N.lxor a b) b = a.
Proof. now rewrite N.lxor_assoc, N.lxor_nilpotent, N.lxor_0_r. Qed.

(* ------- linéarité du registre ------- *)
Lemma step0_lxor a b : step0 (N.lxor a b) = N.lxor (step0 a) (step0 b).
Proof.
  unfold step0. rewrite div2_lxor, odd_lxor, lxor_swap. f_equal.
  destruct (N.odd a), (N.odd b); reflexivity.
Qed.
Lemma steps_lxor n a b : steps n (N.lxor a b) = N.lxor (steps n a) (steps n b).
Proof. revert a b; induction n; intros; simpl; [reflexivity|]. now rewrite step0_lxor, IHn. Qed.
Lemma step0_2 u : step0 (2 * u) = u.
Proof. unfold step0. now rewrite odd_2, div2_2, N.lxor_0_r. Qed.
Lemma steps_pow2 n u : steps n (2 ^ N.of_nat n * u) = u.
Proof.
  induction n; [change (2 ^ N.of_nat 0) with 1; cbn [steps]; lia|]. cbn [steps]. now rewrite pow2_S, <- N.mul_assoc, step0_2.
Qed.
Lemma steps_add n m x : steps (n + m) x = steps m (steps n x).
Proof. revert x; induction n; intros; simpl; auto. Qed.

(* lire une suite de bits revient à l'ajouter au registre puis à avancer d'autant *)
Lemma run_steps l x : run x l = steps (length l) (N.lxor x (unbits l)).
Proof.
  revert x; induction l as [|b l IH]; intros x.
  - simpl. now rewrite N.lxor_0_r.
  - change (run x (b :: l)) with (run (stepb x b) l). rewrite IH. cbn [length steps unbits]. f_equal.
    unfold stepb. rewrite <- lxor_b2n_2, <- N.lxor_assoc, (step0_lxor (N.lxor x (N.b2n b))). now rewrite step0_2.
Qed.

(* ------- la table ------- *)
Lemma table_eq : table = map (fun i => steps 8 (N.of_nat i)) (seq 0 256).
Proof. vm_compute. reflexivity. Qed.

Lemma table_nth i : i < 256 -> nth (N.to_nat i) table 0 = steps 8 i.
Proof.
  intros H. rewrite table_eq.
  rewrite (nth_indep _ 0 (steps 8 (N.of_nat O))) by (rewrite length_map, length_seq; lia).
  change (steps 8 (N.of_nat O)) with ((fun i => steps 8 (N.of_nat i)) O).
  rewrite map_nth, seq_nth by lia. f_equal. lia.
Qed.

Lemma lxor_split x : x = N.lxor (x mod 256) (2 ^ N.of_nat 8 * (x / 256)).
Proof.
  apply N.bits_inj. intros i. rewrite N.lxor_spec, (N.mul_comm (2 ^ _)), <- N.shiftl_mul_pow2.
  change 256 with (2 ^ 8). rewrite <- N.shiftr_div_pow2. change (N.of_nat 8) with 8.
  destruct (N.lt_ge_cases i 8).
  - rewrite N.mod_pow2_bits_low, N.shiftl_spec_low by assumption. now rewrite xorb_false_r.
  - rewrite N.mod_pow2_bits_high, N.shiftl_spec_high', N.shiftr_spec' by assumption.
    rewrite xorb_false_l. f_equal. lia.
Qed.

Lemma stept_run x b : stept x b = run x (nbits 8 (bn b)).
Proof.
  rewrite run_steps, nbits_length. unfold stept.
  rewrite table_nth by (apply N.mod_lt; lia).
  replace (unbits (nbits 8 (bn b))) with (bn b).
  2:{ rewrite <- (app_nil_r (nbits 8 (bn b))), unbits_app_nbits by apply bn_lt. simpl unbits. lia. }
  rewrite (lxor_split (N.lxor x (bn b))) at 3. now rewrite steps_lxor, steps_pow2.
Qed.

Theorem crc32_tab_correct l : crc32_tab l = crc32 l.
Proof.
  unfold crc32_tab, crc32. f_equal. generalize ones. induction l as [|b l IH]; intros x; [reflexivity|].
  cbn [fold_left]. rewrite IH, stept_run. unfold bits, run. cbn [flat_map]. now rewrite fold_left_app.
Qed.

(* ------- le registre est bien le reste ------- *)
Lemma step0_lt x : x < 2 ^ 32 -> step0 x < 2 ^ 32.
Proof.
  intros H. apply lxor_lt; [|destruct (N.odd x); reflexivity].
  pose proof (odd_div2 x). lia.
Qed.
Lemma steps_lt n x : x < 2 ^ 32 -> steps n x < 2 ^ 32.
Proof. revert x; induction n; intros; simpl; auto using step0_lt. Qed.
Lemma run_lt l x : x < 2 ^ 32 -> run x l < 2 ^ 32.
Proof.
  revert x; induction l as [|b l IH]; intros x H; [exact H|]. apply IH, step0_lt, lxor_lt; [exact H|].
  destruct b; reflexivity.
Qed.

Lemma revb_lxor n a b : revb n (N.lxor a b) = N.lxor (revb n a) (revb n b).
Proof.
  revert a b; induction n; intros; [reflexivity|]. cbn [revb].
  rewrite div2_lxor, odd_lxor, IHn, lxor_swap. f_equal.
  destruct (N.odd a), (N.odd b); simpl xorb; simpl N.b2n;
    rewrite ?N.mul_0_l, ?N.lxor_nilpotent, ?N.lxor_0_r, ?N.lxor_0_l; reflexivity.
Qed.
Lemma revb_double n y : y < 2 ^ N.of_nat n -> revb (S n) y = 2 * revb n y.
Proof.
  revert y; induction n as [|n IH]; intros y H.
  - simpl in H. replace y with 0 by lia. reflexivity.
  - rewrite pow2_S in H. pose proof (odd_div2 y).
    change (revb (S (S n)) y) with (N.lxor (N.b2n (N.odd y) * 2 ^ N.of_nat (S n)) (revb (S n) (N.div2 y))).
    rewrite IH by lia. cbn [revb]. rewrite lxor_double, pow2_S. f_equal. lia.
Qed.
Lemma revb_lt n x : revb n x < 2 ^ N.of_nat n.
Proof.
  revert x; induction n as [|n IH]; intros x; [reflexivity|]. cbn [revb]. apply lxor_lt.
  - rewrite pow2_S. assert (2 ^ N.of_nat n <> 0) by (apply N.pow_nonzero; lia). destruct (N.odd x); simpl N.b2n; lia.
  - specialize (IH (N.div2 x)). rewrite pow2_S. lia.
Qed.

Lemma revb_step0 x : x < 2 ^ 32 ->
  revb 32 (step0 x) = N.lxor (2 * revb 32 x) (if N.odd x then G else 0).
Proof.
  intros H. pose proof (odd_div2 x) as D. unfold step0. rewrite revb_lxor.
  assert (Hy : N.div2 x < 2 ^ N.of_nat 31) by (change (2 ^ N.of_nat 31) with 2147483648; lia).
  rewrite (revb_double 31 (N.div2 x) Hy).
  change (revb 32 x) with (N.lxor (N.b2n (N.odd x) * 2 ^ N.of_nat 31) (revb 31 (N.div2 x))).
  rewrite lxor_double. generalize (2 * revb 31 (N.div2 x)). intros z. destruct (N.odd x).
  - replace (revb 32 P) with (N.lxor (2 ^ 32) G) by (vm_compute; reflexivity).
    change (2 * (N.b2n true * 2 ^ N.of_nat 31)) with (2 ^ 32).
    rewrite <- N.lxor_assoc. f_equal. apply N.lxor_comm.
  - change (revb 32 0) with 0. change (2 * (N.b2n false * 2 ^ N.of_nat 31)) with 0.
    now rewrite N.lxor_0_l.
Qed.

Lemma pmul_step q b : pmul (2 * q + N.b2n b) G = N.lxor (2 * pmul q G) (if b then G else 0).
Proof.
  destruct b, q as [|q]; simpl N.b2n; rewrite ?N.add_0_r, ?N.lxor_0_r; try reflexivity.
  change (pmul (2 * N.pos q + 1) G) with (N.lxor G (2 * pmulp q G)). apply N.lxor_comm.
Qed.

Lemma run_dividend m : exists q, dividend m = N.lxor (pmul q G) (revb 32 (run ones m)).
Proof.
  induction m as [|b m [q IH]] using rev_ind.
  - exists 0. vm_compute. reflexivity.
  - set (d := run ones m) in *.
    assert (Hd : d < 2 ^ 32) by (apply run_lt; reflexivity).
    exists (2 * q + N.b2n (N.odd (N.lxor d (N.b2n b)))).
    replace (run ones (m ++ [b])) with (step0 (N.lxor d (N.b2n b))) by (unfold run; now rewrite fold_left_app).
    rewrite revb_step0 by (apply lxor_lt; [exact Hd|destruct b; reflexivity]).
    rewrite pmul_step. set (g := if N.odd _ then G else 0).
    rewrite (N.lxor_comm (2 * revb 32 _)), <- N.lxor_assoc, lxor_cancel.
    rewrite revb_lxor, !lxor_double, <- N.lxor_assoc, <- lxor_double, <- IH.
    unfold dividend, msg. rewrite fold_left_app, length_app, Nat.add_1_r, pow2_S. cbn [fold_left].
    set (M := fold_left _ m 0). rewrite !lxor_double, lxor_pow2.
    replace (2 ^ 32 * (2 * M)) with (2 * (2 ^ 32 * M)) by lia.
    replace (2 * 2 ^ N.of_nat (length m) * ones) with (2 * (2 ^ N.of_nat (length m) * ones)) by lia.
    rewrite !N.lxor_assoc. f_equal. rewrite N.lxor_comm. f_equal. destruct b; vm_compute; reflexivity.
Qed.

Lemma revb_ones r : revb 32 (N.lxor r ones) = N.lxor (revb 32 r) ones.
Proof. rewrite revb_lxor. f_equal. Qed.

Lemma revb_top n x b : x < 2 ^ N.of_nat n ->
  revb (S n) (N.lxor (N.b2n b * 2 ^ N.of_nat n) x) = N.b2n b + 2 * revb n x.
Proof.
  intros H. rewrite revb_lxor, (revb_double n x H), <- lxor_b2n_2. f_equal. clear.
  induction n as [|n IH]; [now destruct b|].
  change (revb (S (S n)) ?y) with (N.lxor (N.b2n (N.odd y) * 2 ^ N.of_nat (S n)) (revb (S n) (N.div2 y))).
  replace (N.b2n b * 2 ^ N.of_nat (S n)) with (2 * (N.b2n b * 2 ^ N.of_nat n)) by (rewrite pow2_S; lia).
  now rewrite odd_2, div2_2, IH.
Qed.
Lemma revb_invol n x : x < 2 ^ N.of_nat n -> revb n (revb n x) = x.
Proof.
  revert x; induction n as [|n IH]; intros x H; [simpl in *; lia|].
  rewrite pow2_S in H. pose proof (odd_div2 x).
  change (revb (S n) x) with (N.lxor (N.b2n (N.odd x) * 2 ^ N.of_nat n) (revb n (N.div2 x))).
  rewrite revb_top by apply revb_lt. rewrite IH; lia.
Qed.

Theorem crc32_poly l : crc_spec (bits l) (crc32 l).
Proof.
  exists (revb 32 (run ones (bits l))). split; [split|].
  - apply revb_lt.
  - apply run_dividend.
  - unfold crc32. rewrite revb_ones, revb_invol; [reflexivity|]. apply run_lt. reflexivity.
Qed.

(* unicité du reste : [crc_spec] définit une seule valeur *)
Lemma pmulp_ge q : 2 ^ 32 <= pmulp q G.
Proof.
  induction q as [q IH|q IH|]; cbn [pmulp]; [|lia|discriminate].
  destruct (N.lt_ge_cases (N.lxor G (2 * pmulp q G)) (2 ^ 33)) as [H|H]; [exfalso|lia].
  apply lt_shiftr in H. rewrite N.shiftr_lxor in H. change (N.shiftr G 33) with 0 in H.
  rewrite N.lxor_0_l in H. apply lt_shiftr in H. lia.
Qed.
Lemma pmul_double n g : pmul (N.double n) g = 2 * pmul n g.
Proof. now destruct n. Qed.
Lemma pmul_succ_double n g : pmul (N.succ_double n) g = N.lxor g (2 * pmul n g).
Proof. destruct n; [now rewrite N.lxor_0_r|reflexivity]. Qed.
Lemma pmul_lxor a b g : pmul (N.lxor a b) g = N.lxor (pmul a g) (pmul b g).
Proof.
  destruct a as [|p], b as [|q]; try (now rewrite ?N.lxor_0_l, ?N.lxor_0_r).
  simpl N.lxor. cbn [pmul]. revert q; induction p as [p IH|p IH|]; intros [q|q|]; cbn [Pos.lxor pmulp];
    rewrite ?pmul_double, ?pmul_succ_double, ?IH, ?lxor_double; cbn [pmul pmulp]; try reflexivity.
  - now rewrite lxor_swap, N.lxor_nilpotent, N.lxor_0_l.
  - now rewrite N.lxor_assoc.
  - now rewrite N.lxor_comm, <- N.lxor_assoc, N.lxor_nilpotent, N.lxor_0_l.
  - rewrite <- !N.lxor_assoc. f_equal. apply N.lxor_comm.
  - apply N.lxor_comm.
  - now rewrite <- N.lxor_assoc, N.lxor_nilpotent, N.lxor_0_l.
  - now rewrite N.lxor_nilpotent.
Qed.
Theorem is_rem_unique a r r' : is_rem a r -> is_rem a r' -> r = r'.
Proof.
  intros [H [q E]] [H' [q' E']].
  assert (X : pmul (N.lxor q q') G = N.lxor r r').
  { rewrite pmul_lxor. apply N.lxor_eq. rewrite lxor_swap, <- E, <- E'. apply N.lxor_nilpotent. }
  destruct (N.lxor q q') as [|p].
  - symmetry in X. now apply N.lxor_eq in X.
  - pose proof (pmulp_ge p). pose proof (lxor_lt r r' 32 H H'). cbn [pmul] in X. lia.
Qed.
Corollary crc_spec_unique m c c' : crc_spec m c -> crc_spec m c' -> c = c'.
Proof. intros [r [H ->]] [r' [H' ->]]. now rewrite (is_rem_unique _ _ _ H H'). Qed.

Lemma crc32_lt l : crc32 l < 2 ^ 32.
Proof. apply lxor_lt; [apply run_lt|]; reflexivity. Qed.

(* ------- contrôle à la réception et détection d'erreurs ------- *)
(* trame = données puis 4 octets de contrôle, poids faible d'abord *)
Definition fcs_ok (f : list byte) : bool :=
  (4 <=? length f)%nat && (unle (skipn (length f - 4) f) =? crc32_tab (firstn (length f - 4) f)).
Definition add_fcs (l : list byte) : list byte := l ++ le 4 (crc32_tab l).

Lemma step0_inj0 x : x < 2 ^ 32 -> step0 x = 0 -> x = 0.
Proof.
  intros H E. pose proof (odd_div2 x) as D. unfold step0 in E. apply N.lxor_eq in E. rewrite E in D.
  destruct (N.odd x); simpl N.b2n in D; [exfalso; unfold P in D; lia|lia].
Qed.
Lemma steps_inj0 n x : x < 2 ^ 32 -> steps n x = 0 -> x = 0.
Proof. revert x; induction n; intros x H E; [exact E|]. apply step0_inj0; auto using step0_lt. Qed.
Lemma steps_inj n x y : x < 2 ^ 32 -> y < 2 ^ 32 -> steps n x = steps n y -> x = y.
Proof.
  intros Hx Hy E. apply N.lxor_eq, (steps_inj0 n); [now apply lxor_lt|]. now rewrite steps_lxor, E, N.lxor_nilpotent.
Qed.

(* une trame est acceptée si et seulement si le registre finit sur le résidu fixe *)
Lemma fcs_ok_residue f : (4 <= length f)%nat -> fcs_ok f = true <-> run ones (bits f) = steps 32 ones.
Proof.
  intros H. unfold fcs_ok. replace (4 <=? length f)%nat with true by (symmetry; now apply Nat.leb_le).
  rewrite crc32_tab_correct, andb_true_l, N.eqb_eq.
  set (d := firstn (length f - 4) f). set (c := skipn (length f - 4) f).
  assert (Hc : length c = 4%nat) by (unfold c; rewrite length_skipn; lia).
  replace (bits f) with (bits d ++ bits c) by (rewrite <- bits_app; unfold d, c; now rewrite firstn_skipn).
  unfold run at 1. rewrite fold_left_app. fold (run ones (bits d)). fold (run (run ones (bits d)) (bits c)).
  rewrite (run_steps (bits c)), bits_length, Hc, unbits_bits. change (8 * 4)%nat with 32%nat.
  assert (Hu : unle c < 2 ^ 32) by (pose proof (unle_lt c) as U; rewrite Hc in U; exact U).
  assert (Hr : run ones (bits d) < 2 ^ 32) by (apply run_lt; reflexivity).
  unfold crc32. set (r := run ones (bits d)) in *. split; intros E.
  - rewrite E, <- N.lxor_assoc, N.lxor_nilpotent, N.lxor_0_l. reflexivity.
  - apply steps_inj in E; [|now apply lxor_lt|reflexivity].
    rewrite <- E, <- N.lxor_assoc, N.lxor_nilpotent, N.lxor_0_l. reflexivity.
Qed.

Theorem fcs_ok_add l : fcs_ok (add_fcs l) = true.
Proof.
  unfold fcs_ok, add_fcs. rewrite length_app, le_length, Nat.add_sub.
  rewrite firstn_app, firstn_all, Nat.sub_diag, skipn_app, skipn_all, Nat.sub_diag. cbn [firstn skipn app].
  rewrite app_nil_r, unle_le by (rewrite crc32_tab_correct; apply crc32_lt).
  rewrite N.eqb_refl, andb_true_r. apply Nat.leb_le. lia.
Qed.

Fixpoint xorl (a b : list bool) : list bool :=
  match a, b with x :: a, y :: b => xorb x y :: xorl a b | _, _ => [] end.

(* [e] : motif d'erreur, une rafale non vide d'au plus 32 bits placée n'importe où *)
Definition burst (e : list bool) : Prop :=
  exists i b j, e = repeat false i ++ b ++ repeat false j /\ (length b <= 32)%nat /\ In true b.

Lemma xorl_length a b : length a = length b -> length (xorl a b) = length a.
Proof. revert b; induction a; intros [|y b] H; simpl in *; auto; discriminate. Qed.
Lemma unbits_xorl a b : length a = length b -> unbits (xorl a b) = N.lxor (unbits a) (unbits b).
Proof.
  revert b; induction a as [|x a IH]; intros [|y b] H; try discriminate; [reflexivity|].
  injection H as H. cbn [xorl unbits]. rewrite IH by exact H.
  rewrite <- !lxor_b2n_2, lxor_double, lxor_swap. f_equal. now destruct x, y.
Qed.
Lemma unbits_zeros i l : unbits (repeat false i ++ l) = 2 ^ N.of_nat i * unbits l.
Proof. induction i; [change (2 ^ N.of_nat 0) with 1; cbn [repeat app]; lia|]. cbn [repeat app unbits]. rewrite IHi, pow2_S. simpl N.b2n. lia. Qed.
Lemma unbits_pad b j : unbits (b ++ repeat false j) = unbits b.
Proof.
  induction b as [|x b IH]; cbn [app unbits]; [|now rewrite IH].
  rewrite <- (app_nil_r (repeat false j)), unbits_zeros. simpl unbits. lia.
Qed.
Lemma unbits_nz b : In true b -> unbits b <> 0.
Proof.
  induction b as [|x b IH]; intros H; [destruct H|]. cbn [unbits].
  destruct H as [->|H]; [simpl N.b2n; lia|]. specialize (IH H). lia.
Qed.

Lemma burst_run e : burst e -> steps (length e) (unbits e) <> 0.
Proof.
  intros (i & b & j & -> & Hl & Hb). rewrite unbits_zeros, unbits_pad, length_app, repeat_length, steps_add, steps_pow2.
  intros E. apply (unbits_nz b Hb). apply steps_inj0 in E; [exact E|].
  eapply N.lt_le_trans; [apply unbits_lt|]. apply N.pow_le_mono_r; lia.
Qed.

Theorem burst_detected f f' e :
  fcs_ok f = true -> length e = length (bits f) -> bits f' = xorl (bits f) e -> burst e -> fcs_ok f' = false.
Proof.
  intros Hf He Hx Hb.
  assert (L : length f' = length f).
  { apply (f_equal (@length bool)) in Hx. rewrite xorl_length, !bits_length in Hx by lia. lia. }
  assert (H4 : (4 <= length f)%nat).
  { unfold fcs_ok in Hf. apply andb_true_iff in Hf as [Hf _]. now apply Nat.leb_le in Hf. }
  destruct (fcs_ok f') eqn:E; [exfalso|reflexivity].
  apply fcs_ok_residue in Hf; [|exact H4]. apply fcs_ok_residue in E; [|lia].
  rewrite Hx, run_steps, xorl_length, unbits_xorl, <- N.lxor_assoc, steps_lxor in E by lia.
  rewrite run_steps in Hf. rewrite Hf in E. rewrite <- He in E.
  apply (burst_run e Hb). apply (f_equal (N.lxor (steps 32 ones))) in E.
  now rewrite <- N.lxor_assoc, N.lxor_nilpotent, N.lxor_0_l in E.
Qed.

(* cas particulier : un seul bit inversé, à la position i *)
Corollary single_bit_detected f f' i j :
  fcs_ok f = true -> (i + 1 + j)%nat = length (bits f) ->
  bits f' = xorl (bits f) (repeat false i ++ [true] ++ repeat false j) -> fcs_ok f' = false.
Proof.
  intros Hf Hl Hx. eapply burst_detected; [exact Hf| |exact Hx|].
  - rewrite !length_app, !repeat_length. simpl. lia.
  - exists i, [true], j. repeat split; [simpl; lia|now left].
Qed.
