(* Somme de contrôle Internet (RFC 1071) : complément à un de la somme en complément à un des mots de 16 bits. *)
From Stdlib Require Import ZArith NArith List Lia Bool ZifyBool ZifyNat ZifyN.
From AizelinNet Require Import Bytes.
Import ListNotations.
Open Scope N_scope.
Ltac Zify.zify_post_hook ::= Z.to_euclidean_division_equations.

Definition oadd (a b : N) : N := let s := a + b in if s <? 65536 then s else s - 65535.
Fixpoint wsum (l : list byte) : N :=
  match l with
  | x :: y :: r => oadd (256 * bn x + bn y) (wsum r)
  | [x] => 256 * bn x      (* octet impair complété par un zéro *)
  | [] => 0
  end.
Definition cksum (l : list byte) : N := 65535 - wsum l.
(* contrôle du récepteur selon la RFC : la somme, champ compris, vaut 0xFFFF *)
Definition rfc_ok (l : list byte) : bool := wsum l =? 65535.

(* même somme sans repli *)
Fixpoint psum (l : list byte) : N :=
  match l with x :: y :: r => 256 * bn x + bn y + psum r | [x] => 256 * bn x | [] => 0 end.

Lemma pair_ind (P : list byte -> Prop) :
  P [] -> (forall x, P [x]) -> (forall x y r, P r -> P (x :: y :: r)) -> forall l, P l.
Proof.
  intros H0 H1 H2 l. assert (A : P l /\ forall x, P (x :: l)).
  { induction l as [|x l [A B]]; [auto|]. split; [apply B|]. intros y. now apply H2. }
  apply A.
Qed.

Lemma wsum_spec l : wsum l <= 65535 /\ wsum l mod 65535 = psum l mod 65535 /\ (wsum l = 0 <-> psum l = 0).
Proof.
  induction l as [|x|x y r (A & B & C)] using pair_ind; cbn [wsum psum].
  - lia.
  - pose proof (bn_lt x). lia.
  - pose proof (bn_lt x). pose proof (bn_lt y). unfold oadd.
    destruct (N.ltb_spec (256 * bn x + bn y + wsum r) 65536); lia.
Qed.

Lemma psum_app a b : Nat.Even (length a) -> psum (a ++ b) = psum a + psum b.
Proof.
  induction a as [|x|x y r IH] using pair_ind; intros H.
  - reflexivity.
  - destruct H as [k H]. simpl in H. lia.
  - cbn [app psum]. rewrite IH; [lia|]. destruct H as [k H]. exists (k - 1)%nat. simpl in H. lia.
Qed.

Lemma psum_be2 c b : c < 65536 -> psum (be 2 c ++ b) = c + psum b.
Proof. intros H. cbn [be le rev app psum]. rewrite !bn_nb. lia. Qed.

(* remplir le champ avec [cksum] (champ à zéro) rend la somme valide ; la seule autre valeur acceptée par le
   contrôle de la RFC est 0xFFFF à la place de 0 *)
Theorem cksum_verifies a b c : Nat.Even (length a) -> c < 65536 -> psum (a ++ be 2 0 ++ b) <> 0 ->
  rfc_ok (a ++ be 2 c ++ b) = true <->
  c = cksum (a ++ be 2 0 ++ b) \/ (c = 65535 /\ cksum (a ++ be 2 0 ++ b) = 0).
Proof.
  intros Ha Hc Hz. unfold rfc_ok, cksum. rewrite N.eqb_eq.
  destruct (wsum_spec (a ++ be 2 c ++ b)) as (A & B & C). destruct (wsum_spec (a ++ be 2 0 ++ b)) as (A' & B' & C').
  assert (E : psum (a ++ be 2 c ++ b) = psum (a ++ be 2 0 ++ b) + c)
    by (rewrite (psum_app a (be 2 c ++ b)), (psum_app a (be 2 0 ++ b)), !psum_be2 by (assumption || lia); lia).
  rewrite E in *.
  generalize dependent (wsum (a ++ be 2 c ++ b)). generalize dependent (wsum (a ++ be 2 0 ++ b)).
  generalize dependent (psum (a ++ be 2 0 ++ b)). intros. lia.
Qed.

(* un octet changé change la somme : aucun octet faux ne passe le contrôle *)
Lemma psum_byte a b : exists w k, (w = 1 \/ w = 256) /\ forall x, psum (a ++ x :: b) = w * bn x + k.
Proof.
  induction a as [|y|y z r (w & k & Hw & IH)] using pair_ind.
  - destruct b as [|y b]; [exists 256, 0|exists 256, (bn y + psum b)]; split; auto; intros; cbn [app psum]; lia.
  - exists 1, (256 * bn y + psum b). split; auto; intros; cbn [app psum]; lia.
  - exists w, (256 * bn y + bn z + k). split; auto; intros. cbn [app psum]. rewrite IH. lia.
Qed.
Theorem byte_error_detected a b x x' : x <> x' -> rfc_ok (a ++ x :: b) = true -> rfc_ok (a ++ x' :: b) = false.
Proof.
  intros Hx H. unfold rfc_ok in *. apply N.eqb_eq in H. apply N.eqb_neq. intros H'.
  assert (bn x <> bn x') by (intros E; now apply Hx, bn_inj).
  destruct (psum_byte a b) as (w & k & Hw & E).
  destruct (wsum_spec (a ++ x :: b)) as (_ & B & _). destruct (wsum_spec (a ++ x' :: b)) as (_ & B' & _).
  rewrite H, E in B. rewrite H', E in B'. pose proof (bn_lt x). pose proof (bn_lt x'). destruct Hw as [-> | ->]; lia.
Qed.
