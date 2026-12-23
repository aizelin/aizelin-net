(* Octets, entiers petit-boutistes et gros-boutistes, bits d'un octet dans l'ordre de la ligne. *)
From Stdlib Require Import ZArith NArith List Lia Bool ZifyBool ZifyNat ZifyN.
From Stdlib Require Export Strings.Byte.
Import ListNotations.
Open Scope N_scope.
Ltac Zify.zify_post_hook ::= Z.to_euclidean_division_equations.

Definition bn (b : byte) : N := Byte.to_N b.
Definition nb (n : N) : byte := match Byte.of_N (n mod 256) with Some b => b | None => x00 end.
Definition len (l : list byte) : N := N.of_nat (length l).

Lemma bn_lt b : bn b < 256.
Proof. unfold bn. pose proof (Byte.to_N_bounded b). lia. Qed.

Lemma bn_nb n : bn (nb n) = n mod 256.
Proof.
  unfold bn, nb. destruct (Byte.of_N (n mod 256)) eqn:E.
  - now apply Byte.to_of_N.
  - apply Byte.of_N_None_iff in E. lia.
Qed.

Lemma nb_bn b : nb (bn b) = b.
Proof.
  unfold nb. pose proof (bn_lt b). rewrite N.mod_small by assumption.
  unfold bn. now rewrite Byte.of_to_N.
Qed.

Lemma bn_inj a b : bn a = bn b -> a = b.
Proof. intros H. now rewrite <- (nb_bn a), H, nb_bn. Qed.

(* petit-boutiste sur k octets, et sa lecture *)
Fixpoint le (k : nat) (n : N) : list byte :=
  match k with O => [] | S k => nb n :: le k (n / 256) end.
Fixpoint unle (l : list byte) : N :=
  match l with [] => 0 | b :: r => bn b + 256 * unle r end.

Lemma le_length k n : length (le k n) = k.
Proof. revert n; induction k; intros; simpl; auto. Qed.

Lemma pow256_S k : 256 ^ N.of_nat (S k) = 256 * 256 ^ N.of_nat k.
Proof. rewrite Nat2N.inj_succ, N.pow_succ_r'. reflexivity. Qed.

Lemma unle_le k n : n < 256 ^ N.of_nat k -> unle (le k n) = n.
Proof.
  revert n; induction k as [|k IH]; intros n H.
  - simpl in *. lia.
  - rewrite pow256_S in H. cbn [le unle]. rewrite IH, bn_nb by lia. lia.
Qed.

Lemma unle_lt l : unle l < 256 ^ N.of_nat (length l).
Proof.
  induction l as [|b r IH]; [simpl; lia|].
  cbn [length unle]. rewrite pow256_S. pose proof (bn_lt b). lia.
Qed.

Lemma le_unle l : le (length l) (unle l) = l.
Proof.
  induction l as [|b r IH]; [reflexivity|].
  cbn [length unle le]. pose proof (bn_lt b).
  replace ((bn b + 256 * unle r) / 256) with (unle r) by lia. rewrite IH. f_equal.
  apply bn_inj. rewrite bn_nb. lia.
Qed.

(* gros-boutiste (ordre du réseau) *)
Definition be (k : nat) (n : N) : list byte := rev (le k n).
Definition unbe (l : list byte) : N := unle (rev l).

Lemma be_length k n : length (be k n) = k.
Proof. unfold be. now rewrite length_rev, le_length. Qed.

Lemma unbe_be k n : n < 256 ^ N.of_nat k -> unbe (be k n) = n.
Proof. intros. unfold unbe, be. rewrite rev_involutive. now apply unle_le. Qed.

Lemma be_unbe l : be (length l) (unbe l) = l.
Proof. unfold be, unbe. rewrite <- (length_rev l), le_unle. apply rev_involutive. Qed.

Lemma unbe_lt l : unbe l < 256 ^ N.of_nat (length l).
Proof. unfold unbe. rewrite <- length_rev. apply unle_lt. Qed.

(* bits, poids faible d'abord : l'ordre d'émission d'Ethernet *)
Fixpoint nbits (k : nat) (n : N) : list bool :=
  match k with O => [] | S k => N.odd n :: nbits k (N.div2 n) end.
Fixpoint unbits (l : list bool) : N :=
  match l with [] => 0 | b :: r => N.b2n b + 2 * unbits r end.
Definition bits (l : list byte) : list bool := flat_map (fun b => nbits 8 (bn b)) l.

Lemma nbits_length k n : length (nbits k n) = k.
Proof. revert n; induction k; intros; simpl; auto. Qed.

Lemma bits_length l : length (bits l) = (8 * length l)%nat.
Proof. unfold bits. induction l; [reflexivity|]. cbn [flat_map]. rewrite length_app, nbits_length, IHl. simpl length. lia. Qed.

Lemma bits_app a b : bits (a ++ b) = bits a ++ bits b.
Proof. apply flat_map_app. Qed.

Lemma odd_div2 n : N.b2n (N.odd n) + 2 * N.div2 n = n.
Proof. rewrite (N.div2_odd n) at 3. lia. Qed.

Lemma pow2_S k : 2 ^ N.of_nat (S k) = 2 * 2 ^ N.of_nat k.
Proof. rewrite Nat2N.inj_succ, N.pow_succ_r'. reflexivity. Qed.

Lemma unbits_app_nbits k n r : n < 2 ^ N.of_nat k -> unbits (nbits k n ++ r) = n + 2 ^ N.of_nat k * unbits r.
Proof.
  revert n; induction k as [|k IH]; intros n H.
  - change (2 ^ N.of_nat 0) with 1 in *. cbn [nbits app]. lia.
  - rewrite pow2_S in *. cbn [nbits app unbits]. pose proof (odd_div2 n).
    rewrite IH by (destruct (N.odd n); simpl N.b2n in *; lia). lia.
Qed.

Lemma unbits_bits l : unbits (bits l) = unle l.
Proof.
  induction l as [|b r IH]; [reflexivity|].
  unfold bits in *. cbn [flat_map]. rewrite unbits_app_nbits, IH by apply bn_lt. reflexivity.
Qed.

Lemma unbits_lt l : unbits l < 2 ^ N.of_nat (length l).
Proof.
  induction l as [|b r IH]; [simpl; lia|].
  cbn [length unbits]. rewrite pow2_S. destruct b; simpl N.b2n; lia.
Qed.
