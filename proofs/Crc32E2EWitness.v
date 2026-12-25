(** Témoins de [crc32_binary] : états initiaux concrets vérifiant toutes ses hypothèses (vecteur "123456789", le même avec un
    octet faux, tampon vide), et exécution calculée du binaire depuis ces états, sans les preuves du compilateur.
    Disposition : binaire en 0, 200 octets de pile, puis le tampon ; adresse de retour 4096 (hors mémoire). *)
From Stdlib Require Import ZArith NArith List Lia String.
Import ListNotations.
Require Import coqutil.Byte coqutil.Map.Interface coqutil.Map.Properties coqutil.Map.OfListWord.
Require Import coqutil.Word.Bitwidth coqutil.Word.Properties.
Require Import bedrock2.Syntax bedrock2.Memory bedrock2.Map.Separation bedrock2.Map.SeparationLogic bedrock2.Scalars bedrock2.Array.
Require Import compiler.LowerPipeline compiler.Registers.
Require Import riscv.Spec.Decode riscv.Platform.RiscvMachine.
From AizelinNet Require Import Bytes Crc32 Test Machine Crc32E2E.
From AizelinNet Require ChecksumWitness.
From Stdlib Require Import Zmod.Bits.
Local Open Scope Z_scope. Local Open Scope list_scope. Local Open Scope string_scope.

Local Notation word := (bits 32).
Local Notation W z := (bits.of_Z 32 z).
Local Notation octets a l := (array ptsto (bits.of_Z 32 1) a l).

Definition blen : Z := Eval vm_compute in Z.of_nat (List.length binary_crc).
Lemma blen_ok : Z.of_nat (List.length binary_crc) = blen.
Proof. vm_compute. reflexivity. Qed.
Definition stack_lo0 : word := W blen.
Definition stack_hi0 : word := Eval vm_compute in (W (blen + 200)).
Definition buf0 : word := stack_hi0.
Definition ret0 : word := W 4096.

Definition mem0 (l : list byte) : mem32 := map.of_list_word_at (W 0) (binary_crc ++ repeat Byte.x00 200 ++ l).
Definition reg0 (a0 a1 : word) (r : Z) : word :=
  if (r =? 1)%Z then ret0 else if (r =? 2)%Z then stack_hi0 else if (r =? 10)%Z then a0 else if (r =? 11)%Z then a1 else W 0.
Definition regs0 (a0 a1 : word) : regs32 :=
  fold_right (fun k m => map.put m (Z.of_nat k) (reg0 a0 a1 (Z.of_nat k))) map.empty (seq 1 31).

(** État initial : appel de [crc32] sur le tampon [l], longueur annoncée [a1]. *)
Definition init (l : list byte) (a1 : word) : RM :=
  {| getRegs := regs0 buf0 a1;
     getPc := W entry_crc;
     getNextPc := Zmod.add (W entry_crc) (W 4);
     getMem := mem0 l;
     getXAddrs := map (fun k => W (Z.of_nat k)) (seq 0 (Z.to_nat blen));
     getLog := [];
     getTrace := Some [] |}.

Lemma init_regs a0 a1 : forall r, 0 < r < 32 -> exists w, map.get (regs0 a0 a1) r = Some w.
Proof.
  intros r Hr.
  assert (C : forallb (fun k => match map.get (regs0 a0 a1) (Z.of_nat k) with Some _ => true | None => false end) (seq 1 31) = true)
    by (vm_compute; reflexivity).
  rewrite forallb_forall in C. specialize (C (Z.to_nat r) ltac:(apply in_seq; lia)).
  rewrite Z2Nat.id in C by lia. destruct (map.get (regs0 a0 a1) r) as [w|]; [eauto|discriminate].
Qed.

Lemma init_mem (l : list byte) (a1 : word) : Z.of_nat (List.length l) <= 1000 ->
  (ptsto_bytes (W 0) binary_crc * mem_available stack_lo0 stack_hi0 * octets buf0 l * emp True)%sep
    (getMem (init l a1)).
Proof.
  intros Hl. apply sep_emp_True_r. cbn [getMem init].
  assert (H : ptsto_bytes (W 0) (binary_crc ++ repeat Byte.x00 200 ++ l) (mem0 l)).
  { assert (Hlen : Z.of_nat (List.length (binary_crc ++ repeat Byte.x00 200 ++ l)) <= 2 ^ 32).
    { rewrite !length_app, repeat_length, !Nat2Z.inj_add, blen_ok. unfold blen. lia. }
    exact (proj2 (array1_iff_eq_of_list_word_at (map := mem32) (W 0) _ Hlen _) eq_refl). }
  assert (H' : (ptsto_bytes (W 0) binary_crc * ptsto_bytes stack_lo0 (repeat Byte.x00 200) *
                ptsto_bytes buf0 l)%sep (mem0 l)).
  { apply ChecksumWitness.bytes3; [| |exact H].
    - rewrite blen_ok. reflexivity.
    - rewrite repeat_length. reflexivity. }
  eapply Proper_sep_impl1; [| |exact H'].
  - intros m1 H1. eapply Proper_sep_impl1; [reflexivity| |exact H1].
    intros m2 H2. exists (repeat Byte.x00 200). apply sep_emp_l. split; [reflexivity|exact H2].
  - intros m3 H3. exact H3.
Qed.

Lemma init_loaded (l : list byte) (a1 : word) :
  loaded_crc (init l a1) (W 0) stack_lo0 stack_hi0 ret0.
Proof.
  unfold loaded_crc. split.
  { intros i Hi. rewrite blen_ok in Hi. cbn [getXAddrs init].
    apply in_map_iff. exists (Z.to_nat i). split; [|apply in_seq; lia].
    rewrite Z2Nat.id by lia. change (W 0) with (@Zmod.zero (2 ^ 32)). rewrite Zmod.add_0_l. reflexivity. }
  split; [reflexivity|].
  split; [vm_compute; discriminate|].
  split; [vm_compute; reflexivity|].
  split.
  { cbn [getPc init]. change (W 0) with (@Zmod.zero (2 ^ 32)). rewrite Zmod.add_0_l. reflexivity. }
  split; [reflexivity|].
  split; [vm_compute; reflexivity|].
  split; [vm_compute; reflexivity|].
  split; [vm_compute; reflexivity|].
  split; [apply init_regs|discriminate].
Qed.

(** * Les données *)
Definition vec : list byte := txt "123456789".
Definition bad_vec : list byte := txt "123456780".

Theorem witness_crc : exists k final r,
  steps k (init vec (W 9)) = Some final /\ getPc final = ret0 /\
  map.get (getRegs final) 10 = Some r /\ Zmod.unsigned r = 0xCBF43926.
Proof.
  destruct (crc32_binary (init vec (W 9)) (W 0) stack_lo0 stack_hi0 ret0 buf0 (W 9) vec (emp True))
    as (k & final & r & Hs & Hp & Hr & Hv & _).
  - apply init_mem. vm_compute. discriminate.
  - apply init_loaded.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - exists k, final, r. repeat (split; [assumption|]). rewrite Hv. vm_compute. reflexivity.
Qed.

(** Cas fautif : un octet faux, le binaire rend une autre valeur. *)
Theorem witness_crc_faux : exists k final r,
  steps k (init bad_vec (W 9)) = Some final /\ getPc final = ret0 /\
  map.get (getRegs final) 10 = Some r /\ Zmod.unsigned r = 0xB2288182.
Proof.
  destruct (crc32_binary (init bad_vec (W 9)) (W 0) stack_lo0 stack_hi0 ret0 buf0 (W 9) bad_vec (emp True))
    as (k & final & r & Hs & Hp & Hr & Hv & _).
  - apply init_mem. vm_compute. discriminate.
  - apply init_loaded.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - exists k, final, r. repeat (split; [assumption|]). rewrite Hv. vm_compute. reflexivity.
Qed.

(** Tampon vide. *)
Theorem witness_crc_vide : exists k final r,
  steps k (init [] (W 0)) = Some final /\ getPc final = ret0 /\
  map.get (getRegs final) 10 = Some r /\ Zmod.unsigned r = 0.
Proof.
  destruct (crc32_binary (init [] (W 0)) (W 0) stack_lo0 stack_hi0 ret0 buf0 (W 0) [] (emp True))
    as (k & final & r & Hs & Hp & Hr & Hv & _).
  - apply init_mem. vm_compute. discriminate.
  - apply init_loaded.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - exists k, final, r. repeat (split; [assumption|]). rewrite Hv. vm_compute. reflexivity.
Qed.

(** * Contre-épreuve : exécution calculée du binaire (sans le théorème ni le compilateur prouvé) *)
Definition obs (l : list byte) (a1 : Z) : option Z := option_map snd (ChecksumWitness.run_to 3000 (init l (W a1))).

(** Dernier cas : longueur annoncée trop courte, le CRC est celui des huit premiers octets seulement. *)
Example computed_crc :
  [obs vec 9; obs bad_vec 9; obs [] 0; obs vec 8]
  = [Some 0xCBF43926; Some 0xB2288182; Some 0; Some (Z.of_N (crc32 (firstn 8 vec)))].
Proof. vm_compute. reflexivity. Qed.

Print Assumptions witness_crc.
Print Assumptions witness_crc_faux.
Print Assumptions witness_crc_vide.
Print Assumptions computed_crc.
