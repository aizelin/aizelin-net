(** Témoins de [crc32_binary] : états initiaux concrets vérifiant toutes ses hypothèses (vecteur "123456789", le même avec un
    octet faux, tampon vide, tampon impair entre deux voisins avec deux appels à la suite), cas d'échec, et exécution calculée du binaire depuis ces états, sans les preuves du compilateur.
    Disposition : binaire en 0, 200 octets de pile, puis le tampon ; adresse de retour 4096 (hors mémoire). *)
From Stdlib Require Import ZArith NArith List Lia String.
Import ListNotations.
Require Import coqutil.Byte coqutil.Map.Interface coqutil.Map.Properties coqutil.Map.OfListWord.
Require Import coqutil.Word.Bitwidth coqutil.Word.Properties.
Require Import bedrock2.Syntax bedrock2.Memory bedrock2.Map.Separation bedrock2.Map.SeparationLogic bedrock2.Scalars bedrock2.Array.
Require Import compiler.LowerPipeline compiler.Registers.
Require Import riscv.Spec.Decode riscv.Platform.RiscvMachine.
From AizelinNet Require Import Bytes Crc32 Test Machine ChecksumE2E Crc32E2E.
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

(** État initial : [l] placé après la pile, appel de [crc32] à l'adresse [a0], longueur annoncée [a1]. *)
Definition init_at (a0 : word) (l : list byte) (a1 : word) : RM :=
  {| getRegs := regs0 a0 a1;
     getPc := W entry_crc;
     getNextPc := Zmod.add (W entry_crc) (W 4);
     getMem := mem0 l;
     getXAddrs := map (fun k => W (Z.of_nat k)) (seq 0 (Z.to_nat blen));
     getLog := [];
     getTrace := Some [] |}.
Definition init (l : list byte) (a1 : word) : RM := init_at buf0 l a1.

Lemma init_regs a0 a1 : forall r, 0 < r < 32 -> exists w, map.get (regs0 a0 a1) r = Some w.
Proof.
  intros r Hr.
  assert (C : forallb (fun k => match map.get (regs0 a0 a1) (Z.of_nat k) with Some _ => true | None => false end) (seq 1 31) = true)
    by (vm_compute; reflexivity).
  rewrite forallb_forall in C. specialize (C (Z.to_nat r) ltac:(apply in_seq; lia)).
  rewrite Z2Nat.id in C by lia. destruct (map.get (regs0 a0 a1) r) as [w|]; [eauto|discriminate].
Qed.

Lemma init_mem (a0 : word) (l : list byte) (a1 : word) : Z.of_nat (List.length l) <= 1000 ->
  (ptsto_bytes (W 0) binary_crc * mem_available stack_lo0 stack_hi0 * octets buf0 l * emp True)%sep
    (getMem (init_at a0 l a1)).
Proof.
  intros Hl. apply sep_emp_True_r. cbn [getMem init_at].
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

Lemma init_loaded (a0 : word) (l : list byte) (a1 : word) :
  loaded_crc (init_at a0 l a1) (W 0) stack_lo0 stack_hi0 ret0.
Proof.
  unfold loaded_crc. split.
  { intros i Hi. rewrite blen_ok in Hi. cbn [getXAddrs init_at].
    apply in_map_iff. exists (Z.to_nat i). split; [|apply in_seq; lia].
    rewrite Z2Nat.id by lia. change (W 0) with (@Zmod.zero (2 ^ 32)). rewrite Zmod.add_0_l. reflexivity. }
  split; [reflexivity|].
  split; [vm_compute; discriminate|].
  split; [vm_compute; reflexivity|].
  split.
  { cbn [getPc init_at]. change (W 0) with (@Zmod.zero (2 ^ 32)). rewrite Zmod.add_0_l. reflexivity. }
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

(** * Tampon à une adresse impaire, entre deux octets voisins, et deux appels à la suite *)
Definition buf1 : word := Eval vm_compute in (W (blen + 201)).
Definition buf2 : word := Eval vm_compute in (W (blen + 210)).
Definition init_odd : RM := init_at buf1 ([Byte.xee] ++ vec ++ [Byte.xdd]) (W 9).
(** Toute la mémoire : code, pile (contenu quelconque), voisin de gauche, tampon, voisin de droite. *)
Definition mem_odd : mem32 -> Prop :=
  (ptsto_bytes (W 0) binary_crc * mem_available stack_lo0 stack_hi0 * octets buf1 vec *
   (octets buf0 [Byte.xee] * octets buf2 [Byte.xdd]))%sep.

Lemma init_mem_odd : mem_odd (getMem init_odd).
Proof.
  pose proof (init_mem buf1 ([Byte.xee] ++ vec ++ [Byte.xdd]) (W 9) ltac:(vm_compute; discriminate)) as H.
  apply (proj1 (sep_emp_True_r _ _)) in H. unfold mem_odd, init_odd.
  assert (H' : (ptsto_bytes (W 0) binary_crc * mem_available stack_lo0 stack_hi0 *
                (ptsto_bytes buf0 [Byte.xee] * ptsto_bytes buf1 vec * ptsto_bytes buf2 [Byte.xdd]))%sep
                 (getMem (init_at buf1 ([Byte.xee] ++ vec ++ [Byte.xdd]) (W 9)))).
  { eapply Proper_sep_impl1; [reflexivity| |exact H].
    intros m Hm. apply ChecksumWitness.bytes3; [vm_compute; reflexivity|vm_compute; reflexivity|exact Hm]. }
  unfold ptsto_bytes in *. ecancel_assumption.
Qed.

(** Premier appel sur le tampon (retour en 4096), second sur l'octet voisin 0xEE (retour en 4100), depuis l'état final du
    premier où seuls pc, ra, a0 et a1 sont rechargés ([recall]).  Mémoire hors pile inchangée après chacun. *)
Theorem witness_crc_deux_appels : exists k1 final1 r1 k2 final2 r2,
  steps k1 init_odd = Some final1 /\ getPc final1 = ret0 /\
  map.get (getRegs final1) 10 = Some r1 /\ Zmod.unsigned r1 = 0xCBF43926 /\
  mem_odd (getMem final1) /\ code_ready binary_crc (W 0) stack_hi0 final1 /\
  steps k2 (recall final1 (W 0) (W 4100) buf0 (W 1)) = Some final2 /\ getPc final2 = W 4100 /\
  map.get (getRegs final2) 10 = Some r2 /\ Zmod.unsigned r2 = 0x95B020F2 /\
  mem_odd (getMem final2) /\ code_ready binary_crc (W 0) stack_hi0 final2 /\
  getLog final2 = [].
Proof.
  destruct (crc32_binary init_odd (W 0) stack_lo0 stack_hi0 ret0 buf1 (W 9) vec
              (octets buf0 [Byte.xee] * octets buf2 [Byte.xdd])%sep)
    as (k1 & f1 & r1 & Hs1 & Hp1 & Hr1 & Hv1 & _ & Hm1 & _ & Hl1 & Hc1).
  - exact init_mem_odd.
  - apply init_loaded.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - destruct (crc32_binary (recall f1 (W 0) (W 4100) buf0 (W 1)) (W 0) stack_lo0 stack_hi0 (W 4100) buf0 (W 1) [Byte.xee]
                (octets buf1 vec * octets buf2 [Byte.xdd])%sep)
      as (k2 & f2 & r2 & Hs2 & Hp2 & Hr2 & Hv2 & _ & Hm2 & _ & Hl2 & Hc2).
    + cbn [recall getMem]. ecancel_assumption.
    + apply recall_loaded; [exact Hc1|reflexivity|vm_compute; discriminate|vm_compute; reflexivity|vm_compute; reflexivity].
    + cbn [recall getRegs]. rewrite map.get_put_diff by discriminate. apply map.get_put_same.
    + cbn [recall getRegs]. apply map.get_put_same.
    + vm_compute. reflexivity.
    + exists k1, f1, r1, k2, f2, r2.
      split; [exact Hs1|]. split; [exact Hp1|]. split; [exact Hr1|].
      split; [rewrite Hv1; vm_compute; reflexivity|].
      split; [exact Hm1|]. split; [exact Hc1|].
      split; [exact Hs2|]. split; [exact Hp2|]. split; [exact Hr2|].
      split; [rewrite Hv2; vm_compute; reflexivity|].
      split; [unfold mem_odd; ecancel_assumption|]. split; [exact Hc2|].
      rewrite Hl2. cbn [recall getLog]. rewrite Hl1. reflexivity.
Qed.

(** * Contre-épreuve : exécution calculée du binaire (sans le théorème ni le compilateur prouvé) *)
Definition obs (l : list byte) (a1 : Z) : option Z := option_map snd (ChecksumWitness.run_to 3000 (init l (W a1))).

(** Dernier cas : longueur annoncée trop courte, le CRC est celui des huit premiers octets seulement. *)
Example computed_crc :
  [obs vec 9; obs bad_vec 9; obs [] 0; obs vec 8]
  = [Some 0xCBF43926; Some 0xB2288182; Some 0; Some (Z.of_N (crc32 (firstn 8 vec)))].
Proof. vm_compute. reflexivity. Qed.

(** Hypothèse violée : code non exécutable, la machine échoue au premier pas (échec du modèle, pas manque de pas). *)
Definition init_noexec : RM :=
  let m := init vec (W 9) in
  {| getRegs := getRegs m; getPc := getPc m; getNextPc := getNextPc m; getMem := getMem m; getXAddrs := [];
     getLog := getLog m; getTrace := getTrace m |}.
Example noexec_echoue :
  (match stepf init_noexec with None => true | _ => false end, match stepf (init vec (W 9)) with None => true | _ => false end)
  = (true, false).
Proof. vm_compute. reflexivity. Qed.

Print Assumptions witness_crc.
Print Assumptions witness_crc_faux.
Print Assumptions witness_crc_vide.
Print Assumptions computed_crc.
Print Assumptions witness_crc_deux_appels.
Print Assumptions noexec_echoue.
