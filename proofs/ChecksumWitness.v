(** Témoins de [ChecksumE2E] sur la trame UDP de spec/Test.v : états initiaux concrets vérifiant toutes les hypothèses des deux
    théorèmes (en-tête IPv4 accepté, le même avec un octet faux refusé, segment UDP de longueur impaire avec pseudo-en-tête),
    et exécution calculée du binaire depuis ces états, sans les preuves du compilateur.  Deux appels à la suite depuis un même état.
    Disposition : binaire en 0, 200 octets de pile, puis le tampon ; adresse de retour 4096 (hors mémoire). *)
From Stdlib Require Import ZArith NArith List Lia String.
Import ListNotations.
Require Import coqutil.Byte coqutil.Map.Interface coqutil.Map.Properties coqutil.Map.OfListWord.
Require Import coqutil.Word.Bitwidth coqutil.Word.Properties.
Require Import bedrock2.Syntax bedrock2.Memory bedrock2.Map.Separation bedrock2.Map.SeparationLogic bedrock2.Scalars bedrock2.Array.
Require Import compiler.LowerPipeline compiler.Registers.
Require Import riscv.Spec.Decode riscv.Platform.RiscvMachine.
From AizelinNet Require Import Bytes Checksum Frames Test ChecksumCode ChecksumC Machine ChecksumE2E.
From Stdlib Require Import Zmod.Bits.
Local Open Scope Z_scope. Local Open Scope list_scope. Local Open Scope string_scope.

Local Notation word := (bits 32).
Local Notation W z := (bits.of_Z 32 z).
Local Notation octets a l := (array ptsto (bits.of_Z 32 1) a l).

Definition blen : Z := Eval vm_compute in Z.of_nat (List.length binary_net).
Lemma blen_ok : Z.of_nat (List.length binary_net) = blen.
Proof. vm_compute. reflexivity. Qed.
Definition stack_lo0 : word := W blen.
Definition stack_hi0 : word := Eval vm_compute in (W (blen + 200)).
Definition buf0 : word := stack_hi0.
Definition ret0 : word := W 4096.

Definition mem0 (l : list byte) : mem32 := map.of_list_word_at (W 0) (binary_net ++ repeat Byte.x00 200 ++ l).
Definition reg0 (a0 a1 : word) (r : Z) : word :=
  if (r =? 1)%Z then ret0 else if (r =? 2)%Z then stack_hi0 else if (r =? 10)%Z then a0 else if (r =? 11)%Z then a1 else W 0.
Definition regs0 (a0 a1 : word) : regs32 :=
  fold_right (fun k m => map.put m (Z.of_nat k) (reg0 a0 a1 (Z.of_nat k))) map.empty (seq 1 31).

(** État initial : appel de [f] sur le tampon [l], second argument [a1]. *)
Definition init (f : string) (l : list byte) (a1 : word) : RM :=
  {| getRegs := regs0 buf0 a1;
     getPc := W (entry f);
     getNextPc := Zmod.add (W (entry f)) (W 4);
     getMem := mem0 l;
     getXAddrs := map (fun k => W (Z.of_nat k)) (seq 0 (Z.to_nat blen));
     getLog := [];
     getTrace := Some [] |}.

(** Trois blocs d'octets contigus, séparés (listes quelconques : aucune n'est dépliée). *)
Lemma bytes3 (p q r : word) (a b c : list byte) (m : mem32) :
  q = Zmod.add p (Zmod.mul (W 1) (W (Z.of_nat (List.length a)))) ->
  r = Zmod.add q (Zmod.mul (W 1) (W (Z.of_nat (List.length b)))) ->
  ptsto_bytes p (a ++ b ++ c) m -> (ptsto_bytes p a * ptsto_bytes q b * ptsto_bytes r c)%sep m.
Proof.
  intros -> -> H. unfold ptsto_bytes in *.
  seprewrite_in (@array_append' 32 _ mem32 _ byte) H. seprewrite_in (@array_append' 32 _ mem32 _ byte) H.
  ecancel_assumption.
Qed.

Lemma init_regs a0 a1 : forall r, 0 < r < 32 -> exists w, map.get (regs0 a0 a1) r = Some w.
Proof.
  intros r Hr.
  assert (C : forallb (fun k => match map.get (regs0 a0 a1) (Z.of_nat k) with Some _ => true | None => false end) (seq 1 31) = true)
    by (vm_compute; reflexivity).
  rewrite forallb_forall in C. specialize (C (Z.to_nat r) ltac:(apply in_seq; lia)).
  rewrite Z2Nat.id in C by lia. destruct (map.get (regs0 a0 a1) r) as [w|]; [eauto|discriminate].
Qed.


Lemma init_mem (f : string) (l : list byte) (a1 : word) : Z.of_nat (List.length l) <= 1000 ->
  (ptsto_bytes (W 0) binary_net * mem_available stack_lo0 stack_hi0 * octets buf0 l * emp True)%sep
    (getMem (init f l a1)).
Proof.
  intros Hl. apply sep_emp_True_r. cbn [getMem init].
  assert (H : ptsto_bytes (W 0) (binary_net ++ repeat Byte.x00 200 ++ l) (mem0 l)).
  { assert (Hlen : Z.of_nat (List.length (binary_net ++ repeat Byte.x00 200 ++ l)) <= 2 ^ 32).
    { rewrite !length_app, repeat_length, !Nat2Z.inj_add, blen_ok. unfold blen. lia. }
    exact (proj2 (array1_iff_eq_of_list_word_at (map := mem32) (W 0) _ Hlen _) eq_refl). }
  assert (H' : (ptsto_bytes (W 0) binary_net * ptsto_bytes stack_lo0 (repeat Byte.x00 200) *
                ptsto_bytes buf0 l)%sep (mem0 l)).
  { apply bytes3; [| |exact H].
    - rewrite blen_ok. reflexivity.
    - rewrite repeat_length. reflexivity. }
  eapply Proper_sep_impl1; [| |exact H'].
  - intros m1 H1. eapply Proper_sep_impl1; [reflexivity| |exact H1].
    intros m2 H2. exists (repeat Byte.x00 200). apply sep_emp_l. split; [reflexivity|exact H2].
  - intros m3 H3. exact H3.
Qed.

Lemma init_loaded (f : string) (l : list byte) (a1 : word) :
  loaded (init f l a1) (W 0) stack_lo0 stack_hi0 ret0 f.
Proof.
  unfold loaded. split.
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
(* l'en-tête IPv4 de la trame UDP : octets 14 à 33 *)
Definition hdr : list byte := firstn 20 (skipn 14 udp_frame).
(* le même, octet 10 (somme) changé *)
Definition bad_hdr : list byte := set_nth 10 (nb 0x62) hdr.
(* pseudo-en-tête et segment UDP : 25 octets *)
Definition seg : list byte := pseudo 0x0A000001 0x0A000002 13 ++ firstn 13 (skipn 34 udp_frame).

Theorem witness_ip_ok : exists k final r,
  steps k (init "ip_ok" hdr (W 0)) = Some final /\ getPc final = ret0 /\
  map.get (getRegs final) 10 = Some r /\ Zmod.unsigned r = 1.
Proof.
  destruct (ip_ok_binary (init "ip_ok" hdr (W 0)) (W 0) stack_lo0 stack_hi0 ret0 buf0 hdr (emp True))
    as (k & final & r & Hs & Hp & Hr & Hv & _).
  - apply init_mem. vm_compute. discriminate.
  - apply init_loaded.
  - vm_compute. reflexivity.
  - reflexivity.
  - exists k, final, r. repeat (split; [assumption|]). rewrite Hv. vm_compute. reflexivity.
Qed.

(** Cas fautif : un octet faux, le binaire rend 0. *)
Theorem witness_ip_refused : exists k final r,
  steps k (init "ip_ok" bad_hdr (W 0)) = Some final /\ getPc final = ret0 /\
  map.get (getRegs final) 10 = Some r /\ Zmod.unsigned r = 0.
Proof.
  destruct (ip_ok_binary (init "ip_ok" bad_hdr (W 0)) (W 0) stack_lo0 stack_hi0 ret0 buf0 bad_hdr (emp True))
    as (k & final & r & Hs & Hp & Hr & Hv & _).
  - apply init_mem. vm_compute. discriminate.
  - apply init_loaded.
  - vm_compute. reflexivity.
  - reflexivity.
  - exists k, final, r. repeat (split; [assumption|]). rewrite Hv. vm_compute. reflexivity.
Qed.

(** Longueur impaire : le segment UDP reçu, pseudo-en-tête compris, a une somme de contrôle nulle. *)
Theorem witness_udp_odd : List.length seg = 25%nat /\ exists k final r,
  steps k (init "inet_sum" seg (W 25)) = Some final /\ getPc final = ret0 /\
  map.get (getRegs final) 10 = Some r /\ Zmod.unsigned r = 0.
Proof.
  split; [reflexivity|].
  destruct (inet_sum_binary (init "inet_sum" seg (W 25)) (W 0) stack_lo0 stack_hi0 ret0 buf0 (W 25) seg (emp True))
    as (k & final & r & Hs & Hp & Hr & Hv & _).
  - apply init_mem. vm_compute. discriminate.
  - apply init_loaded.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. discriminate.
  - exists k, final, r. repeat (split; [assumption|]). rewrite Hv. vm_compute. reflexivity.
Qed.

(** * Contre-épreuve : exécution calculée du binaire (sans le théorème ni le compilateur prouvé) *)
Fixpoint run_to (fuel : nat) (m : RM) : option (nat * Z) :=
  if Zmod.eqb (getPc m) ret0 then
    match map.get (getRegs m) 10 with Some r => Some (0%nat, Zmod.unsigned r) | None => None end else
  match fuel with
  | O => None
  | S f => match stepf m with
           | Some m1 => match run_to f m1 with Some (n, v) => Some (S n, v) | None => None end
           | None => None
           end
  end.

Definition obs (f : string) (l : list byte) (a1 : Z) : option Z :=
  option_map snd (run_to 2000 (init f l (W a1))).

Example computed_runs :
  [obs "ip_ok" hdr 0; obs "ip_ok" bad_hdr 0; obs "inet_sum" seg 25; obs "inet_sum" hdr 20; obs "inet_sum" [] 0;
   obs "inet_sum" [Byte.xab] 1;
   (* retenue au second repli : 0x1FFFF, puis 0x10000, puis 1 *)
   obs "inet_sum" [Byte.xff; Byte.xff; Byte.xff; Byte.xff; Byte.x00; Byte.x01] 6]
  = [Some 1; Some 0; Some 0; Some 0; Some 65535; Some (65535 - 0xAB00); Some 65534].
Proof. vm_compute. reflexivity. Qed.

(** * Deux appels à la suite : en-tête juste, puis en-tête faux juste derrière *)
Definition bufb : word := Eval vm_compute in (W (blen + 220)).
Definition init_two : RM := init "ip_ok" (hdr ++ bad_hdr) (W 0).
(** Toute la mémoire : code, pile (contenu quelconque), les deux en-têtes. *)
Definition mem_two : mem32 -> Prop :=
  (ptsto_bytes (W 0) binary_net * mem_available stack_lo0 stack_hi0 * octets buf0 hdr * octets bufb bad_hdr)%sep.

Lemma init_mem_two : mem_two (getMem init_two).
Proof.
  pose proof (init_mem "ip_ok" (hdr ++ bad_hdr) (W 0) ltac:(vm_compute; discriminate)) as H.
  apply (proj1 (sep_emp_True_r _ _)) in H. unfold mem_two, init_two.
  seprewrite_in (@array_append' 32 _ mem32 _ byte) H.
  replace bufb with (Zmod.add buf0 (Zmod.mul (W 1) (W (Z.of_nat (List.length hdr))))) by (vm_compute; reflexivity).
  unfold ptsto_bytes in *. ecancel_assumption.
Qed.

(** Premier appel, [ip_ok] sur l'en-tête juste (retour en 4096) ; second, [inet_sum] sur l'en-tête faux (retour en 4100),
    depuis l'état final du premier où seuls pc, ra, a0 et a1 sont rechargés ([recall_net]).  Mémoire hors pile inchangée
    après chacun. *)
Theorem witness_net_deux_appels : exists k1 final1 r1 k2 final2 r2,
  steps k1 init_two = Some final1 /\ getPc final1 = ret0 /\
  map.get (getRegs final1) 10 = Some r1 /\ Zmod.unsigned r1 = 1 /\
  mem_two (getMem final1) /\ code_ready binary_net (W 0) stack_hi0 final1 /\
  steps k2 (recall_net "inet_sum" final1 (W 0) (W 4100) bufb (W 20)) = Some final2 /\ getPc final2 = W 4100 /\
  map.get (getRegs final2) 10 = Some r2 /\ Zmod.unsigned r2 <> 0 /\
  mem_two (getMem final2) /\ code_ready binary_net (W 0) stack_hi0 final2 /\
  getLog final2 = [].
Proof.
  destruct (ip_ok_binary init_two (W 0) stack_lo0 stack_hi0 ret0 buf0 hdr (octets bufb bad_hdr))
    as (k1 & f1 & r1 & Hs1 & Hp1 & Hr1 & Hv1 & Hm1 & _ & Hl1 & Hc1).
  - exact init_mem_two.
  - apply init_loaded.
  - vm_compute. reflexivity.
  - reflexivity.
  - destruct (inet_sum_binary (recall_net "inet_sum" f1 (W 0) (W 4100) bufb (W 20)) (W 0) stack_lo0 stack_hi0 (W 4100)
                bufb (W 20) bad_hdr (octets buf0 hdr))
      as (k2 & f2 & r2 & Hs2 & Hp2 & Hr2 & Hv2 & Hm2 & _ & Hl2 & Hc2).
    + cbn [recall_net getMem]. ecancel_assumption.
    + apply recall_net_loaded; [exact Hc1|reflexivity|vm_compute; discriminate|vm_compute; reflexivity|vm_compute; reflexivity].
    + cbn [recall_net getRegs]. rewrite map.get_put_diff by discriminate. apply map.get_put_same.
    + cbn [recall_net getRegs]. apply map.get_put_same.
    + vm_compute. reflexivity.
    + vm_compute. discriminate.
    + exists k1, f1, r1, k2, f2, r2.
      split; [exact Hs1|]. split; [exact Hp1|]. split; [exact Hr1|].
      split; [rewrite Hv1; vm_compute; reflexivity|].
      split; [exact Hm1|]. split; [exact Hc1|].
      split; [exact Hs2|]. split; [exact Hp2|]. split; [exact Hr2|].
      split; [rewrite Hv2; vm_compute; discriminate|].
      split; [unfold mem_two; ecancel_assumption|]. split; [exact Hc2|].
      rewrite Hl2. cbn [recall_net getLog]. rewrite Hl1. reflexivity.
Qed.

(** Hypothèse violée : code non exécutable, la machine échoue au premier pas (échec du modèle, pas manque de pas). *)
Definition init_noexec : RM :=
  let m := init "ip_ok" hdr (W 0) in
  {| getRegs := getRegs m; getPc := getPc m; getNextPc := getNextPc m; getMem := getMem m; getXAddrs := [];
     getLog := getLog m; getTrace := getTrace m |}.
Example noexec_net_echoue :
  (match stepf init_noexec with None => true | _ => false end,
   match stepf (init "ip_ok" hdr (W 0)) with None => true | _ => false end) = (true, false).
Proof. vm_compute. reflexivity. Qed.

Print Assumptions witness_ip_ok.
Print Assumptions witness_ip_refused.
Print Assumptions witness_udp_odd.
Print Assumptions computed_runs.
Print Assumptions witness_net_deux_appels.
Print Assumptions noexec_net_echoue.
