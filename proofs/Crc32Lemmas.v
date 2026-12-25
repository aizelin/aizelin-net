(** Lemmes du CRC-32 indépendants du code : un octet vaut huit pas de [step0], et un pas calculé sur des mots de 32 bits. *)
Require Import bedrock2.Semantics coqutil.Word.Bitwidth32 coqutil.Word.Properties.
From Stdlib Require Import NArith ZArith List Lia Bool PeanoNat.
Import ListNotations.
From AizelinNet Require Import Bytes Crc32.
From Stdlib Require Import Zmod.Bits.
Local Open Scope list_scope. Local Open Scope Z_scope.

Local Notation word := (bits 32).
Local Notation W z := (bits.of_Z 32 z).

(** * Modèle : un octet vaut huit pas *)
Lemma octet_steps x b : Crc32.run x (nbits 8 (bn b)) = steps 8 (N.lxor x (bn b)).
Proof.
  rewrite run_steps, nbits_length. do 2 f_equal.
  rewrite <- (app_nil_r (nbits 8 (bn b))), unbits_app_nbits by apply bn_lt. cbn [unbits]. lia.
Qed.

Lemma run_app x l l' : Crc32.run x (l ++ l') = Crc32.run (Crc32.run x l) l'.
Proof. unfold Crc32.run. apply fold_left_app. Qed.

Lemma bits_un b : Bytes.bits [b] = nbits 8 (bn b).
Proof. unfold Bytes.bits. cbn [flat_map]. apply app_nil_r. Qed.

Lemma run_snoc x l b : Crc32.run x (Bytes.bits (l ++ [b])) = steps 8 (N.lxor (Crc32.run x (Bytes.bits l)) (bn b)).
Proof. rewrite bits_app, run_app, bits_un. apply octet_steps. Qed.

Lemma steps_S j x : steps (S j) x = step0 (steps j x).
Proof. replace (S j) with (j + 1)%nat by lia. now rewrite steps_add. Qed.

Lemma steps_O x : steps 0 x = x.
Proof. reflexivity. Qed.
Lemma run_nil x : Crc32.run x (Bytes.bits []) = x.
Proof. reflexivity. Qed.

(** * Mots *)
Lemma w_xor (a b : word) x y : Zmod.unsigned a = Z.of_N x -> Zmod.unsigned b = Z.of_N y ->
  Zmod.unsigned (Zmod.xor a b) = Z.of_N (N.lxor x y).
Proof. intros Ha Hb. rewrite bits.unsigned_xor, Ha, Hb. symmetry. apply N2Z.inj_lxor. Qed.

Lemma w_long (k : Z) : 0 <= k < 2 ^ 32 -> Zmod.unsigned (W k) = k.
Proof. intros H. rewrite bits.unsigned_of_Z. apply Z.mod_small. exact H. Qed.

(** Un pas de bit : décalage, puis ajout du polynôme si le bit sorti vaut 1, choisi par masque. *)
Lemma w_pas (c : word) x : Zmod.unsigned c = Z.of_N x ->
  Zmod.unsigned (Zmod.xor (Semantics.sru c (W 1)) (Zmod.and (W 0xEDB88320) (Zmod.sub (W 0) (Zmod.and c (W 1)))))
  = Z.of_N (step0 x).
Proof.
  intros H. unfold step0. apply w_xor.
  - rewrite unsigned_sru_shamtZ by lia. rewrite H, N2Z.inj_div2, Z.div2_spec. reflexivity.
  - assert (E : Zmod.and c (W 1) = W (Z.b2z (N.odd x))).
    { apply Zmod.unsigned_inj. rewrite bits.unsigned_and, H. change (Zmod.unsigned (W 1)) with (Z.ones 1).
      rewrite Z.land_ones by lia. change (2 ^ 1) with 2. rewrite Zmod_odd.
      replace (Z.odd (Z.of_N x)) with (N.odd x) by (destruct x as [|[]]; reflexivity).
      destruct (N.odd x); reflexivity. }
    rewrite E. destruct (N.odd x); vm_compute; reflexivity.
Qed.

(** Décompter un mot non nul. *)
Lemma w_moins (a : Z) : 1 <= a < 2 ^ 32 -> Zmod.sub (W a) (W 1) = W (a - 1).
Proof.
  intros H. apply Zmod.unsigned_inj. rewrite Zmod.unsigned_sub, (w_long a), (w_long (a - 1)) by lia.
  change (Zmod.unsigned (W 1)) with 1. apply Z.mod_small. lia.
Qed.
