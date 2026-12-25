(** Bout en bout : le binaire RV32IM de [crc32] (compilateur prouvé de bedrock2), exécuté par la sémantique riscv-coq
    ([Run.run1 RV32IM], machine [Minimal]), revient à l'appelant avec dans a0 le CRC-32 du tampon, mémoire inchangée hors pile.
    Théorème : [crc32_binary] ; témoins : Crc32E2EWitness.v.  Binaire séparé de celui de ChecksumE2E.v. *)
From Stdlib Require Import ZArith List String Lia.
Import ListNotations.
Require Import coqutil.Byte coqutil.Map.Interface coqutil.Map.Properties coqutil.Map.OfListWord coqutil.Tactics.fwd.
Require Import coqutil.Datatypes.PropSet coqutil.Word.Bitwidth coqutil.Word.Properties.
Require Import bedrock2.Syntax bedrock2.Semantics bedrock2.LeakageSemantics bedrock2.MetricLogging.
Require Import bedrock2.Map.Separation bedrock2.Map.SeparationLogic bedrock2.Scalars bedrock2.Array.
Require Import bedrock2.FE310CSemantics.
Require bedrock2.MetricLeakageSemantics bedrock2.SemanticsRelations.
Require Import compiler.ExprImp compiler.NameGen compiler.Pipeline compiler.MMIO compiler.LowerPipeline.
Require Import compiler.SeparationLogic compiler.Registers compiler.util.Common.
Require compiler.DivisibleBy4 compiler.RunInstruction coqutil.Word.LittleEndianList.
Require compiler.FlatToRiscvCommon.
Require Import riscv.Spec.Decode riscv.Utility.Utility riscv.Utility.Encode riscv.Utility.InstructionCoercions.
Require Import riscv.Utility.Monads.
Require Import riscv.Platform.RiscvMachine riscv.Platform.MetricRiscvMachine riscv.Platform.MetricMinimal.
From Stdlib Require Import NArith.
Require Import coqutil.Macros.WithBaseName.
From AizelinNet Require Import Bytes Crc32 Crc32C Machine ChecksumE2E.
From AizelinNet Require Crc32Code.
From Stdlib Require Import Zmod.Bits.
Local Open Scope Z_scope. Local Open Scope string_scope. Local Open Scope list_scope.
#[local] Existing Instance riscv.Platform.MetricMinimal.IsMetricRiscvMachineWithLeakage.
#[local] Existing Instance riscv.Platform.MetricMinimal.MetricMinimalMetricPrimitivesParams.
#[local] Existing Instance coqutil.Map.SortedListString.map.
#[local] Existing Instance coqutil.Map.SortedListString.ok.

Local Notation word := (bits 32).
Local Notation W z := (bits.of_Z 32 z).
Local Notation octets a l := (array ptsto (bits.of_Z 32 1) a l).

(** Ce qu'il faut à l'arrivée pour appeler de nouveau : code [code] exécutable en [p_funcs], [nextPc], pile, registres définis et
    trace de fuite présente.  La présence du code en mémoire est dite à part. *)
Definition code_ready (code : list byte) (p_funcs stack_hi : word) (m : RM) : Prop :=
  (forall i, 0 <= i < Z.of_nat (List.length code) -> In (Zmod.add p_funcs (bits.of_Z 32 i)) (getXAddrs m)) /\
  getNextPc m = Zmod.add (getPc m) (bits.of_Z 32 4) /\
  map.get (getRegs m) RegisterNames.sp = Some stack_hi /\
  (forall r, 0 < r < 32 -> exists w, map.get (getRegs m) r = Some w) /\
  getTrace m <> None.

(** * Appel d'une fonction compilée, pour une liste de fonctions quelconque *)
Section Gen.
  Context (fs : list (string * (list string * list string * cmd))) (instrs : list Instruction)
    (finfo : list (string * Z)) (req : Z) (f : string) (pos : Z).
  Hypothesis Hvalid : valid_src_funs fs = true.
  Hypothesis Hcompile : compile compile_ext_call fs = Success (instrs, finfo, req).
  Hypothesis Hnodup : NoDup (map fst fs).
  Hypothesis Hverify : Forall (fun i => verify i RV32IM \/ valid_InvalidInstruction i) instrs.
  Hypothesis Hlen : Z.of_nat (List.length (instrencode instrs)) <= 2 ^ 32.
  Hypothesis Hentry : map.get (map.of_list finfo) f = Some pos.

  Definition gen_run (p_funcs stack_hi ret_addr : word) :=
    @compiler_correct_wp 32 _ mem32 _ ext0 _ _ ext0_ok regs32 (OState MRM) _
      (riscv.Platform.MetricMinimal.IsMetricRiscvMachineWithLeakage) (riscv.Platform.MetricMinimal.MetricMinimalMetricPrimitivesParams)
      regs32_ok net_PR RV32IM _
      compile_ext_call leak_ext_call compile_ext_call_correct0 ltac:(reflexivity)
      fs instrs finfo req f p_funcs stack_hi ret_addr pos Hvalid Hcompile.

(** Un appel source qui ne modifie ni la trace ni la mémoire et rend un mot [r] vérifiant [Q] s'exécute sur le binaire avec
    le même résultat dans a0, toute la mémoire conservée. *)
Lemma call_gen (args : list word) (Q : word -> Prop) (mH : mem32)
  (initial : RM) (p_funcs stack_lo stack_hi ret_addr : word) (R : mem32 -> Prop) :
  pos mod 4 = 0 ->
  (forall (pick_sp : PickSp) kH t,
     LeakageSemantics.call (ext_spec := ext0) (pick_sp := pick_sp) (map.of_list fs) f kH t mH args
       (fun _ t' m' rets => t' = t /\ m' = mH /\ exists r, rets = [r] /\ Q r)) ->
  (forall i, 0 <= i < Z.of_nat (List.length (instrencode instrs)) -> In (Zmod.add p_funcs (bits.of_Z 32 i)) (getXAddrs initial)) ->
  Zmod.unsigned p_funcs mod 4 = 0 ->
  (ptsto_bytes p_funcs (instrencode instrs) * mem_available stack_lo stack_hi * R * eq mH)%sep (getMem initial) ->
  4 * req <= Zmod.unsigned (Zmod.sub stack_hi stack_lo) ->
  Zmod.unsigned (Zmod.sub stack_hi stack_lo) mod 4 = 0 ->
  getPc initial = Zmod.add p_funcs (bits.of_Z 32 (pos)) ->
  getNextPc initial = Zmod.add (getPc initial) (bits.of_Z 32 4) ->
  map.get (getRegs initial) RegisterNames.ra = Some ret_addr ->
  Zmod.unsigned ret_addr mod 4 = 0 ->
  map.get (getRegs initial) RegisterNames.sp = Some stack_hi ->
  arg_regs_contain (getRegs initial) args ->
  (forall r, 0 < r < 32 -> exists w, map.get (getRegs initial) r = Some w) ->
  getTrace initial <> None ->
  exists (n : nat) (final : RM) (r : word),
    steps n initial = Some final /\ getPc final = ret_addr /\
    map.get (getRegs final) 10 = Some r /\ Q r /\
    (ptsto_bytes p_funcs (instrencode instrs) * mem_available stack_lo stack_hi * R * eq mH)%sep (getMem final) /\
    map.only_differ (getRegs initial) reg_class.caller_saved (getRegs final) /\
    getLog final = getLog initial /\
    code_ready (instrencode instrs) p_funcs stack_hi final.
Proof.
  intros He4 Hcall HX Hpf Hsplit Hstk Hstkm Hpc Hnpc Hra Hrm Hsp Hargs Hregs Htr.
  destruct (getTrace initial) as [kL|] eqn:EkL; [clear Htr|congruence].
  pose proof (bytes_program instrs p_funcs Hpf Hverify) as Hiff.
  seprewrite_in Hiff Hsplit.
  assert (Hsplit' : (program RV32IM p_funcs instrs * mem_available stack_lo stack_hi * R * eq mH)%sep (getMem initial))
    by ecancel_assumption.
  destruct Hsplit' as (mrest & mH0 & Hms & Hrest & HW). destruct HW.
  assert (Hmok : machine_ok (iset := RV32IM) p_funcs stack_lo stack_hi instrs mH R (emp True)
                   (mkMetricRiscvMachine initial riscv.Platform.MetricLogging.EmptyMetricLog)).
  { unfold machine_ok; cbn [getMachine getMem getXAddrs getPc getNextPc getRegs].
    split.
    { exists mrest, mH. split; [exact Hms|]. split; [|reflexivity]. apply sep_emp_True_r. exact Hrest. }
    split.
    { intros a Ha. unfold of_list, elem_of.
      assert (Hc : (program RV32IM p_funcs instrs * emp True)%sep (map.of_list_word_at p_funcs (instrencode instrs))).
      { apply (proj2 (sep_emp_True_r _ _)). apply (proj1 (Hiff _)).
        exact (proj2 (array1_iff_eq_of_list_word_at (map := mem32) p_funcs (instrencode instrs) Hlen _) eq_refl). }
      destruct (Ha _ Hc) as [b Hb]. rewrite map.get_of_list_word_at in Hb; try exact _; try lia.
      pose proof (proj1 (nth_error_Some (instrencode instrs) (Z.to_nat (Zmod.unsigned (Zmod.sub a p_funcs))))
                    ltac:(rewrite Hb; discriminate)) as Hlt.
      pose proof (bits.unsigned_range (Zmod.sub a p_funcs) ltac:(lia)) as Hpos.
      specialize (HX (Zmod.unsigned (Zmod.sub a p_funcs)) ltac:(lia)).
      replace (Zmod.add p_funcs (bits.of_Z 32 (Zmod.unsigned (Zmod.sub a p_funcs)))) with a in HX; [exact HX|].
      rewrite Zmod.of_Z_unsigned. ring. }
    split.
    { rewrite Hpc, Zmod.unsigned_add, bits.unsigned_of_Z. rewrite Z.mod_mod_divide by (exists (2 ^ 30); reflexivity).
      rewrite Z.add_mod by lia. rewrite (Z.mod_mod_divide (pos)) by (exists (2 ^ 30); reflexivity).
      rewrite Hpf, He4. reflexivity. }
    split; [exact Hnpc|].
    split; [exact Hregs|].
    split; [exact Hsp|exact I]. }
  destruct (gen_run p_funcs stack_hi ret_addr nil kL) as (g & pick_sp & Run).
  pose proof (Hcall pick_sp nil (getLog initial)) as Hc.
  assert (Hc' := SemanticsRelations.metricleakage_to_leakage_call _ _ _ _ _ _ _ Hc).
  assert (Hdiv : req <= Zmod.unsigned (Zmod.sub stack_hi stack_lo) / Memory.bytes_per_word 32).
  { change (Memory.bytes_per_word 32) with 4. apply Z.div_le_lower_bound; lia. }
  specialize (Run (getLog initial) mH args bedrock2.MetricLogging.EmptyMetricLog _ _ stack_lo R (emp True)
                (mkMetricRiscvMachine initial riscv.Platform.MetricLogging.EmptyMetricLog)
                Hnodup (Hc' _) Hentry Hdiv Hstkm Hpc Hra Hrm Hargs eq_refl EkL eq_refl Hmok).
  apply runsTo_steps in Run.
  destruct Run as (n & mf & Hsteps & kH' & mH' & retvals & Hrv & (mc' & _ & Hpost) & HtrF & Hod & Hpcf & Hfin).
  destruct Hpost as (Hlog & Hm' & r & Hr & HQ). subst mH' retvals.
  exists n, (getMachine mf), r.
  split; [exact Hsteps|]. split; [exact Hpcf|].
  split.
  { assert (Hg : map.getmany_of_list (getRegs (getMachine mf)) [10] = Some [r]) by exact Hrv.
    unfold map.getmany_of_list in Hg. cbn [List.map] in Hg.
    destruct (map.get (getRegs (getMachine mf)) 10) as [z|]; [|discriminate Hg].
    cbv [List.option_all] in Hg. cbn in Hg. congruence. }
  split; [exact HQ|].
  split.
  { destruct Hfin as ((mrest' & mH'' & Hms' & Hrest' & <-) & _).
    apply (proj1 (sep_emp_True_r _ _)) in Hrest'.
    assert (Hf : (program RV32IM p_funcs instrs * mem_available stack_lo stack_hi * R * eq mH)%sep
                   (getMem (getMachine mf))) by (exists mrest', mH; auto).
    seprewrite Hiff. ecancel_assumption. }
  split; [exact Hod|]. split; [exact Hlog|].
  destruct Hfin as (_ & HXf & _ & HnF & HrF & HspF & _).
  split.
  { intros i Hi. refine (HXf _ _). intros mm Hmm.
    apply (proj1 (sep_emp_True_r _ _)) in Hmm. apply (proj2 (Hiff _)) in Hmm.
    pose proof (proj1 (array1_iff_eq_of_list_word_at (map := mem32) p_funcs (instrencode instrs) Hlen mm) Hmm) as Emm.
    assert (Emm' : mm = map.of_list_word_at p_funcs (instrencode instrs)) by (first [exact Emm | exact (eq_sym Emm)]).
    rewrite Emm'.
    rewrite map.get_of_list_word_at; try exact _; try lia.
    replace (Zmod.sub (Zmod.add p_funcs (bits.of_Z 32 i)) p_funcs) with (bits.of_Z 32 i) by ring.
    rewrite bits.unsigned_of_Z_small by lia.
    destruct (nth_error (instrencode instrs) (Z.to_nat i)) as [b|] eqn:Eb; [eauto|].
    apply nth_error_None in Eb. lia. }
  split; [exact HnF|]. split; [exact HspF|]. split; [exact HrF|].
  change (getTrace (getMachine mf) = Some (g kH')) in HtrF. rewrite HtrF. discriminate.
Qed.
End Gen.

(** * Le binaire *)
Definition fs_crc : list (string * (list string * list string * cmd)) := [("crc32", Crc32Code.crc32)].
Definition compiled_crc := Eval vm_compute in (compile compile_ext_call fs_crc).
Definition instrs_crc := match compiled_crc with Success (i, _, _) => i | _ => nil end.
Definition finfo_crc := match compiled_crc with Success (_, f, _) => f | _ => nil end.
Definition req_stack_crc := match compiled_crc with Success (_, _, r) => r | _ => 0 end.
Definition binary_crc : list byte := instrencode instrs_crc.
Definition entry_crc : Z := match map.get (map.of_list finfo_crc) "crc32" with Some z => z | None => -1 end.

(** Taille du binaire en octets, mots de pile, entrée. *)
Example taille_crc : (List.length binary_crc, req_stack_crc, finfo_crc) = (224%nat, 13, [("crc32", 0)]).
Proof. vm_compute. reflexivity. Qed.

Lemma compile_crc : compile compile_ext_call fs_crc = Success (instrs_crc, finfo_crc, req_stack_crc).
Proof. vm_compute. reflexivity. Qed.
Lemma valid_crc : valid_src_funs fs_crc = true.
Proof. vm_compute. reflexivity. Qed.
Lemma nodup_crc : NoDup (map fst fs_crc).
Proof. cbn [fs_crc map fst]. repeat constructor; cbn; intuition discriminate. Qed.
Lemma verify_crc : Forall (fun i => verify i RV32IM \/ valid_InvalidInstruction i) instrs_crc.
Proof.
  let r := eval vm_compute in instrs_crc in change instrs_crc with r.
  repeat (apply Forall_nil || apply Forall_cons);
    left; (split; [vm_compute; intuition (first [reflexivity | discriminate]) | cbn; auto 8]).
Qed.
Lemma length_crc : Z.of_nat (List.length binary_crc) <= 2 ^ 32.
Proof. vm_compute. discriminate. Qed.
Lemma entry_crc_ok : map.get (map.of_list finfo_crc) "crc32" = Some entry_crc /\ entry_crc mod 4 = 0.
Proof. vm_compute. split; reflexivity. Qed.

(** Hypothèses machine : chargement du code, pile, ABI. *)
Definition loaded_crc (initial : RM) (p_funcs stack_lo stack_hi ret_addr : word) : Prop :=
  (forall i, 0 <= i < Z.of_nat (List.length binary_crc) -> In (Zmod.add p_funcs (bits.of_Z 32 i)) (getXAddrs initial)) /\
  Zmod.unsigned p_funcs mod 4 = 0 /\
  4 * req_stack_crc <= Zmod.unsigned (Zmod.sub stack_hi stack_lo) /\
  Zmod.unsigned (Zmod.sub stack_hi stack_lo) mod 4 = 0 /\
  getPc initial = Zmod.add p_funcs (bits.of_Z 32 (entry_crc)) /\
  getNextPc initial = Zmod.add (getPc initial) (bits.of_Z 32 4) /\
  map.get (getRegs initial) RegisterNames.ra = Some ret_addr /\
  Zmod.unsigned ret_addr mod 4 = 0 /\
  map.get (getRegs initial) RegisterNames.sp = Some stack_hi /\
  (forall r, 0 < r < 32 -> exists w, map.get (getRegs initial) r = Some w) /\
  getTrace initial <> None.

(** [crc_spec] : le résultat est aussi le CRC défini par reste de polynômes (spec/Crc32.v).
    [code_ready] : à l'arrivée, un second appel est possible (voir [recall_loaded]). *)
Theorem crc32_binary (initial : RM) (p_funcs stack_lo stack_hi ret_addr p n : word) (l : list byte)
  (R : mem32 -> Prop) :
  (ptsto_bytes p_funcs binary_crc * mem_available stack_lo stack_hi * octets p l * R)%sep (getMem initial) ->
  loaded_crc initial p_funcs stack_lo stack_hi ret_addr ->
  map.get (getRegs initial) 10 = Some p -> map.get (getRegs initial) 11 = Some n ->
  Z.of_nat (List.length l) = Zmod.unsigned n ->
  exists (k : nat) (final : RM) (r : word),
    steps k initial = Some final /\ getPc final = ret_addr /\
    map.get (getRegs final) 10 = Some r /\ Zmod.unsigned r = Z.of_N (crc32 l) /\
    crc_spec (Bytes.bits l) (Z.to_N (Zmod.unsigned r)) /\
    (ptsto_bytes p_funcs binary_crc * mem_available stack_lo stack_hi * octets p l * R)%sep (getMem final) /\
    map.only_differ (getRegs initial) reg_class.caller_saved (getRegs final) /\
    getLog final = getLog initial /\
    code_ready binary_crc p_funcs stack_hi final.
Proof.
  intros Hmem (HX & Hpf & Hstk & Hstkm & Hpc & Hnpc & Hra & Hrm & Hsp & Hregs & Htr) Ha0 Ha1 Hl.
  assert (Hs : (ptsto_bytes p_funcs binary_crc * mem_available stack_lo stack_hi * R * octets p l)%sep (getMem initial))
    by ecancel_assumption.
  destruct Hs as (m1 & mH & Hms & H1 & H2).
  destruct entry_crc_ok as (He & He4).
  destruct (call_gen fs_crc instrs_crc finfo_crc req_stack_crc "crc32" entry_crc
              valid_crc compile_crc nodup_crc verify_crc length_crc He [p; n] (fun r => Zmod.unsigned r = Z.of_N (crc32 l)) mH
              initial p_funcs stack_lo stack_hi ret_addr R He4) as (k & final & r & Hk & Hp & Hr & HQ & Hm & Ho & Hlog & Hrdy);
    try assumption.
  - intros pick_sp kH t.
    eapply LeakageSemantics.weaken_call.
    + eapply (crc32_ok (pick_sp := pick_sp) (ext_spec := ext0) (ext_spec_ok := ext0_ok) (map.of_list fs_crc) eq_refl
                p n l (emp True) kH t mH).
      split; [apply sep_emp_True_r; exact H2|auto].
    + cbv beta. intros k' t' m' rets (r & -> & Hm' & Ht & _ & Hr). split; [exact Ht|]. split; [exact Hm'|]. eauto.
  - exists m1, mH. auto.
  - unfold arg_regs_contain. cbn [List.length]. let a := eval vm_compute in (List.firstn 2 (reg_class.all reg_class.arg))
      in change (List.firstn 2 (reg_class.all reg_class.arg)) with a.
    unfold map.getmany_of_list. cbn [List.map]. rewrite Ha0, Ha1. reflexivity.
  - exists k, final, r. repeat (split; [assumption|]).
    split; [rewrite HQ, N2Z.id; apply crc32_poly|]. split; [|split; [exact Ho|split; [exact Hlog|exact Hrdy] ] ].
    destruct Hm as (m3 & m4 & Hs3 & H3 & <-).
    assert (Hf : (ptsto_bytes p_funcs binary_crc * mem_available stack_lo stack_hi * R * octets p l)%sep (getMem final))
      by (exists m3, mH; auto).
    ecancel_assumption.
Qed.

(** État d'un nouvel appel : [m], où l'appelant a rechargé ra, a0, a1 et sauté à l'entrée.  Mémoire, adresses exécutables, autres
    registres, journal et trace sont ceux de [m].  Les instructions de l'appelant ne sont pas modélisées. *)
Definition recall (m : RM) (p_funcs ret_addr a0 a1 : word) : RM :=
  {| getRegs := map.put (map.put (map.put (getRegs m) RegisterNames.ra ret_addr) 10 a0) 11 a1;
     getPc := Zmod.add p_funcs (bits.of_Z 32 entry_crc);
     getNextPc := Zmod.add (Zmod.add p_funcs (bits.of_Z 32 entry_crc)) (bits.of_Z 32 4);
     getMem := getMem m;
     getXAddrs := getXAddrs m;
     getLog := getLog m;
     getTrace := getTrace m |}.

Lemma recall_loaded (m : RM) (p_funcs stack_lo stack_hi ret_addr a0 a1 : word) :
  code_ready binary_crc p_funcs stack_hi m ->
  Zmod.unsigned p_funcs mod 4 = 0 ->
  4 * req_stack_crc <= Zmod.unsigned (Zmod.sub stack_hi stack_lo) ->
  Zmod.unsigned (Zmod.sub stack_hi stack_lo) mod 4 = 0 ->
  Zmod.unsigned ret_addr mod 4 = 0 ->
  loaded_crc (recall m p_funcs ret_addr a0 a1) p_funcs stack_lo stack_hi ret_addr.
Proof.
  intros (HX & _ & Hsp & Hregs & Htr) Hpf Hstk Hstkm Hrm.
  unfold loaded_crc, recall; cbn [getRegs getPc getNextPc getXAddrs getTrace].
  split; [exact HX|]. split; [exact Hpf|]. split; [exact Hstk|]. split; [exact Hstkm|].
  split; [reflexivity|]. split; [reflexivity|].
  split. { rewrite !map.get_put_diff by discriminate. apply map.get_put_same. }
  split; [exact Hrm|].
  split. { rewrite !map.get_put_diff by discriminate. exact Hsp. }
  split; [|exact Htr].
  intros r Hr.
  destruct (Z.eq_dec r 11) as [->|N1]; [rewrite map.get_put_same; eauto|rewrite map.get_put_diff by exact N1].
  destruct (Z.eq_dec r 10) as [->|N2]; [rewrite map.get_put_same; eauto|rewrite map.get_put_diff by exact N2].
  destruct (Z.eq_dec r RegisterNames.ra) as [->|N3]; [rewrite map.get_put_same; eauto|rewrite map.get_put_diff by exact N3].
  exact (Hregs r Hr).
Qed.

Print Assumptions crc32_binary.
Print Assumptions recall_loaded.
Print Assumptions taille_crc.
