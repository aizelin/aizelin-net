(** Bout en bout : le binaire RV32IM de [inet_sum] et [ip_ok] (compilateur prouvé de bedrock2), exécuté par la sémantique
    riscv-coq ([Run.run1 RV32IM], machine [Minimal]), revient à l'appelant avec dans a0 la somme de contrôle du modèle, mémoire
    inchangée hors de la pile fournie, et laisse un état depuis lequel un autre appel est possible ([code_ready],
    [recall_net_loaded]).  Théorèmes : [inet_sum_binary], [ip_ok_binary] ; témoins : ChecksumWitness.v. *)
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
From AizelinNet Require Import Bytes Checksum ChecksumCode ChecksumC Machine.
From Stdlib Require Import Zmod.Bits.
Local Open Scope Z_scope. Local Open Scope string_scope. Local Open Scope list_scope.
#[local] Existing Instance riscv.Platform.MetricMinimal.IsMetricRiscvMachineWithLeakage.
#[local] Existing Instance riscv.Platform.MetricMinimal.MetricMinimalMetricPrimitivesParams.
#[local] Existing Instance coqutil.Map.SortedListString.map.
#[local] Existing Instance coqutil.Map.SortedListString.ok.

Local Notation word := (bits 32).
Local Notation W z := (bits.of_Z 32 z).
Local Notation octets a l := (array ptsto (bits.of_Z 32 1) a l).

(** * Le binaire *)
Definition fs_net := &[,inet_sum; ip_ok].
Definition compiled := Eval vm_compute in (compile compile_ext_call fs_net).
Definition instrs_net := match compiled with Success (i, _, _) => i | _ => nil end.
Definition finfo_net := match compiled with Success (_, f, _) => f | _ => nil end.
Definition req_stack_net := match compiled with Success (_, _, r) => r | _ => 0 end.
Definition binary_net : list byte := instrencode instrs_net.
Definition entry (f : string) : Z := match map.get (map.of_list finfo_net) f with Some z => z | None => -1 end.

Eval vm_compute in (List.length binary_net, req_stack_net, finfo_net).

Lemma compile_net : compile compile_ext_call fs_net = Success (instrs_net, finfo_net, req_stack_net).
Proof. vm_compute. reflexivity. Qed.
Lemma valid_net : valid_src_funs fs_net = true.
Proof. vm_compute. reflexivity. Qed.
Lemma nodup_net : NoDup (map fst fs_net).
Proof. cbn [fs_net map fst]. repeat constructor; cbn; intuition discriminate. Qed.

(** Toutes les instructions émises sont des instructions RV32IM bien formées. *)
Lemma verify_net : Forall (fun i => verify i RV32IM \/ valid_InvalidInstruction i) instrs_net.
Proof.
  let r := eval vm_compute in instrs_net in change instrs_net with r.
  repeat (apply Forall_nil || apply Forall_cons);
    left; (split; [vm_compute; intuition (first [reflexivity | discriminate]) | cbn; auto 8]).
Qed.

(** Les octets du binaire sont la mémoire d'instructions attendue par le compilateur (même énoncé que
    [CompilerInvariant.ptsto_bytes_to_program], sans son contexte de disposition mémoire). *)
Lemma bytes_program (instrs : list Instruction) : forall p : word,
  Zmod.unsigned p mod 4 = 0 -> Forall (fun i => verify i RV32IM \/ valid_InvalidInstruction i) instrs ->
  Lift1Prop.iff1 (ptsto_bytes (mem := mem32) p (instrencode instrs)) (program RV32IM p instrs).
Proof.
  induction instrs as [|i instrs IH]; intros p Hp Hv; [reflexivity|].
  inversion Hv as [|? ? Hi Hrest]; subst.
  unfold program in *. rewrite array_cons.
  rewrite <- IH; [|DivisibleBy4.solve_divisibleBy4|assumption].
  cbn [instrencode flat_map]; fold (instrencode instrs).
  cbv [ptsto_bytes]. rewrite array_append'. Morphisms.f_equiv.
  cbv [ptsto_instr truncated_scalar].
  etransitivity.
  { eapply array1_iff_eq_of_list_word_at; try exact _. rewrite LittleEndianList.length_le_split. lia. }
  rewrite !sep_assoc, !sep_emp_emp, <-sep_emp_True_r; Morphisms.f_equiv; [cancel|].
  apply RunInstruction.iff1_emp. intuition auto.
Qed.

(** * Aucune spécification externe : le code n'appelle aucun [interact] *)
Definition ext0 : @LeakageSemantics.ExtSpec 32 _ mem32 := fun _ _ _ _ _ => False.
Lemma ext0_ok : LeakageSemantics.ext_spec.ok ext0.
Proof.
  split.
  - intros; exfalso; unfold ext0 in *; contradiction.
  - intros t mGive act args post1 post2 H Hx; unfold ext0 in *; exact Hx.
  - intros; unfold ext0 in *; assumption.
Qed.

Lemma compile_ext_call_correct0 : forall resvars extcall argvars,
  @FlatToRiscvCommon.compiles_FlatToRiscv_correctly RV32IM 32 _ regs32 _ compile_ext_call leak_ext_call mem32 _ (OState MRM) _ _ _
    ext0 _ compile_ext_call (FlatImp.SInteract resvars extcall argvars).
Proof.
  intros resvars extcall argvars. unfold FlatToRiscvCommon.compiles_FlatToRiscv_correctly.
  intros e pick ik it imH irH imc post Hexec. exfalso. inversion Hexec; subst.
  unfold ext0 in *; contradiction.
Qed.

(** Ce qu'il faut à l'arrivée pour appeler de nouveau : code [code] exécutable en [p_funcs], [nextPc], pile, registres définis et
    trace de fuite présente.  La présence du code en mémoire est dite à part. *)
Definition code_ready (code : list byte) (p_funcs stack_hi : word) (m : RM) : Prop :=
  (forall i, 0 <= i < Z.of_nat (List.length code) -> In (Zmod.add p_funcs (bits.of_Z 32 i)) (getXAddrs m)) /\
  getNextPc m = Zmod.add (getPc m) (bits.of_Z 32 4) /\
  map.get (getRegs m) RegisterNames.sp = Some stack_hi /\
  (forall r, 0 < r < 32 -> exists w, map.get (getRegs m) r = Some w) /\
  getTrace m <> None.

(** * Le compilateur *)
Definition net_run (f : string) (p_funcs stack_hi ret_addr : word)
  (Hentry : map.get (map.of_list finfo_net) f = Some (entry f)) :=
  @compiler_correct_wp 32 _ mem32 _ ext0 _ _ ext0_ok regs32 (OState MRM) _
    (riscv.Platform.MetricMinimal.IsMetricRiscvMachineWithLeakage) (riscv.Platform.MetricMinimal.MetricMinimalMetricPrimitivesParams)
    regs32_ok net_PR RV32IM _
    compile_ext_call leak_ext_call compile_ext_call_correct0 ltac:(reflexivity)
    fs_net instrs_net finfo_net req_stack_net f p_funcs stack_hi ret_addr (entry f) valid_net compile_net.

(** Énoncé machine commun : un appel source qui ne modifie ni la trace ni la mémoire et rend un mot [r] vérifiant [Q]
    s'exécute sur le binaire avec le même résultat dans a0 et la même mémoire, sauf le contenu de la pile
    [stack_lo, stack_hi). *)
Lemma binary_call (f : string) (args : list word) (Q : word -> Prop) (mH : mem32)
  (initial : RM) (p_funcs stack_lo stack_hi ret_addr : word) (R : mem32 -> Prop) :
  map.get (map.of_list finfo_net) f = Some (entry f) ->
  0 <= entry f -> entry f mod 4 = 0 ->
  (forall (pick_sp : PickSp) kH t,
     LeakageSemantics.call (ext_spec := ext0) (pick_sp := pick_sp) (map.of_list fs_net) f kH t mH args
       (fun _ t' m' rets => t' = t /\ m' = mH /\ exists r, rets = [r] /\ Q r)) ->
  (forall i, 0 <= i < Z.of_nat (List.length binary_net) -> In (Zmod.add p_funcs (bits.of_Z 32 i)) (getXAddrs initial)) ->
  Zmod.unsigned p_funcs mod 4 = 0 ->
  (ptsto_bytes p_funcs binary_net * mem_available stack_lo stack_hi * R * eq mH)%sep (getMem initial) ->
  4 * req_stack_net <= Zmod.unsigned (Zmod.sub stack_hi stack_lo) ->
  Zmod.unsigned (Zmod.sub stack_hi stack_lo) mod 4 = 0 ->
  getPc initial = Zmod.add p_funcs (bits.of_Z 32 (entry f)) ->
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
    (ptsto_bytes p_funcs binary_net * mem_available stack_lo stack_hi * R * eq mH)%sep (getMem final) /\
    map.only_differ (getRegs initial) reg_class.caller_saved (getRegs final) /\
    getLog final = getLog initial /\
    code_ready binary_net p_funcs stack_hi final.
Proof.
  intros Hentry He0 He4 Hcall HX Hpf Hsplit Hstk Hstkm Hpc Hnpc Hra Hrm Hsp Hargs Hregs Htr.
  destruct (getTrace initial) as [kL|] eqn:EkL; [clear Htr|congruence].
  pose proof (bytes_program instrs_net p_funcs Hpf verify_net) as Hiff.
  unfold binary_net in Hsplit. seprewrite_in Hiff Hsplit.
  assert (Hsplit' : (program RV32IM p_funcs instrs_net * mem_available stack_lo stack_hi * R * eq mH)%sep (getMem initial))
    by ecancel_assumption.
  destruct Hsplit' as (mrest & mH0 & Hms & Hrest & HW). destruct HW.
  assert (Hmok : machine_ok (iset := RV32IM) p_funcs stack_lo stack_hi instrs_net mH R (emp True)
                   (mkMetricRiscvMachine initial riscv.Platform.MetricLogging.EmptyMetricLog)).
  { unfold machine_ok; cbn [getMachine getMem getXAddrs getPc getNextPc getRegs].
    split.
    { exists mrest, mH. split; [exact Hms|]. split; [|reflexivity]. apply sep_emp_True_r. exact Hrest. }
    split.
    { intros a Ha. unfold of_list, elem_of.
      assert (Hc : (program RV32IM p_funcs instrs_net * emp True)%sep (map.of_list_word_at p_funcs binary_net)).
      { apply (proj2 (sep_emp_True_r _ _)). apply (proj1 (Hiff _)).
        assert (Hlen : Z.of_nat (List.length binary_net) <= 2 ^ 32)
          by (let n := eval vm_compute in (List.length binary_net) in change (List.length binary_net) with n; cbv; discriminate).
        exact (proj2 (array1_iff_eq_of_list_word_at (map := mem32) p_funcs binary_net Hlen _) eq_refl). }
      destruct (Ha _ Hc) as [b Hb]. rewrite map.get_of_list_word_at in Hb; try exact _; try lia.
      pose proof (proj1 (nth_error_Some binary_net (Z.to_nat (Zmod.unsigned (Zmod.sub a p_funcs))))
                    ltac:(rewrite Hb; discriminate)) as Hlt.
      pose proof (bits.unsigned_range (Zmod.sub a p_funcs) ltac:(lia)) as Hpos.
      specialize (HX (Zmod.unsigned (Zmod.sub a p_funcs)) ltac:(lia)).
      replace (Zmod.add p_funcs (bits.of_Z 32 (Zmod.unsigned (Zmod.sub a p_funcs)))) with a in HX; [exact HX|].
      rewrite Zmod.of_Z_unsigned. ring. }
    split.
    { rewrite Hpc, Zmod.unsigned_add, bits.unsigned_of_Z. rewrite Z.mod_mod_divide by (exists (2 ^ 30); reflexivity).
      rewrite Z.add_mod by lia. rewrite (Z.mod_mod_divide (entry f)) by (exists (2 ^ 30); reflexivity).
      rewrite Hpf, He4. reflexivity. }
    split; [exact Hnpc|].
    split; [exact Hregs|].
    split; [exact Hsp|exact I]. }
  destruct (net_run f p_funcs stack_hi ret_addr Hentry nil kL) as (g & pick_sp & Run).
  pose proof (Hcall pick_sp nil (getLog initial)) as Hc.
  assert (Hc' := SemanticsRelations.metricleakage_to_leakage_call _ _ _ _ _ _ _ Hc).
  assert (Hdiv : req_stack_net <= Zmod.unsigned (Zmod.sub stack_hi stack_lo) / Memory.bytes_per_word 32).
  { change (Memory.bytes_per_word 32) with 4. apply Z.div_le_lower_bound; lia. }
  specialize (Run (getLog initial) mH args bedrock2.MetricLogging.EmptyMetricLog _ _ stack_lo R (emp True)
                (mkMetricRiscvMachine initial riscv.Platform.MetricLogging.EmptyMetricLog)
                nodup_net (Hc' _) Hentry Hdiv Hstkm Hpc Hra Hrm Hargs eq_refl EkL eq_refl Hmok).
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
    assert (Hf : (program RV32IM p_funcs instrs_net * mem_available stack_lo stack_hi * R * eq mH)%sep
                   (getMem (getMachine mf))) by (exists mrest', mH; auto).
    unfold binary_net. seprewrite Hiff. ecancel_assumption. }
  split; [exact Hod|]. split; [exact Hlog|].
  assert (Hlen : Z.of_nat (List.length binary_net) <= 2 ^ 32)
    by (let n := eval vm_compute in (List.length binary_net) in change (List.length binary_net) with n; cbv; discriminate).
  destruct Hfin as (_ & HXf & _ & HnF & HrF & HspF & _).
  split.
  { intros i Hi. refine (HXf _ _). intros mm Hmm.
    apply (proj1 (sep_emp_True_r _ _)) in Hmm. apply (proj2 (Hiff _)) in Hmm.
    pose proof (proj1 (array1_iff_eq_of_list_word_at (map := mem32) p_funcs binary_net Hlen mm) Hmm) as Emm.
    assert (Emm' : mm = map.of_list_word_at p_funcs binary_net) by (first [exact Emm | exact (eq_sym Emm)]).
    rewrite Emm'.
    rewrite map.get_of_list_word_at; try exact _; try lia.
    replace (Zmod.sub (Zmod.add p_funcs (bits.of_Z 32 i)) p_funcs) with (bits.of_Z 32 i) by ring.
    rewrite bits.unsigned_of_Z_small by lia.
    destruct (nth_error binary_net (Z.to_nat i)) as [b|] eqn:Eb; [eauto|].
    apply nth_error_None in Eb. lia. }
  split; [exact HnF|]. split; [exact HspF|]. split; [exact HrF|].
  change (getTrace (getMachine mf) = Some (g kH')) in HtrF. rewrite HtrF. discriminate.
Qed.

(** * Les deux théorèmes sur le binaire *)
Lemma entry_inet : map.get (map.of_list finfo_net) "inet_sum" = Some (entry "inet_sum") /\
  0 <= entry "inet_sum" /\ entry "inet_sum" mod 4 = 0.
Proof. vm_compute. intuition discriminate. Qed.
Lemma entry_ip : map.get (map.of_list finfo_net) "ip_ok" = Some (entry "ip_ok") /\
  0 <= entry "ip_ok" /\ entry "ip_ok" mod 4 = 0.
Proof. vm_compute. intuition discriminate. Qed.

(** Hypothèses machine communes : chargement du code, pile, ABI. *)
Definition loaded (initial : RM) (p_funcs stack_lo stack_hi ret_addr : word) (f : string) : Prop :=
  (forall i, 0 <= i < Z.of_nat (List.length binary_net) -> In (Zmod.add p_funcs (bits.of_Z 32 i)) (getXAddrs initial)) /\
  Zmod.unsigned p_funcs mod 4 = 0 /\
  4 * req_stack_net <= Zmod.unsigned (Zmod.sub stack_hi stack_lo) /\
  Zmod.unsigned (Zmod.sub stack_hi stack_lo) mod 4 = 0 /\
  getPc initial = Zmod.add p_funcs (bits.of_Z 32 (entry f)) /\
  getNextPc initial = Zmod.add (getPc initial) (bits.of_Z 32 4) /\
  map.get (getRegs initial) RegisterNames.ra = Some ret_addr /\
  Zmod.unsigned ret_addr mod 4 = 0 /\
  map.get (getRegs initial) RegisterNames.sp = Some stack_hi /\
  (forall r, 0 < r < 32 -> exists w, map.get (getRegs initial) r = Some w) /\
  getTrace initial <> None.

Theorem inet_sum_binary (initial : RM) (p_funcs stack_lo stack_hi ret_addr p n : word) (l : list byte)
  (R : mem32 -> Prop) :
  (ptsto_bytes p_funcs binary_net * mem_available stack_lo stack_hi * octets p l * R)%sep (getMem initial) ->
  loaded initial p_funcs stack_lo stack_hi ret_addr "inet_sum" ->
  map.get (getRegs initial) 10 = Some p -> map.get (getRegs initial) 11 = Some n ->
  Z.of_nat (List.length l) = Zmod.unsigned n -> Zmod.unsigned n <= max_len ->
  exists (k : nat) (final : RM) (r : word),
    steps k initial = Some final /\ getPc final = ret_addr /\
    map.get (getRegs final) 10 = Some r /\ Zmod.unsigned r = Z.of_N (cksum l) /\
    (ptsto_bytes p_funcs binary_net * mem_available stack_lo stack_hi * octets p l * R)%sep (getMem final) /\
    map.only_differ (getRegs initial) reg_class.caller_saved (getRegs final) /\
    getLog final = getLog initial /\
    code_ready binary_net p_funcs stack_hi final.
Proof.
  intros Hmem (HX & Hpf & Hstk & Hstkm & Hpc & Hnpc & Hra & Hrm & Hsp & Hregs & Htr) Ha0 Ha1 Hl Hn.
  assert (Hs : (ptsto_bytes p_funcs binary_net * mem_available stack_lo stack_hi * R * octets p l)%sep (getMem initial))
    by ecancel_assumption.
  destruct Hs as (m1 & mH & Hms & H1 & H2).
  destruct entry_inet as (He & He0 & He4).
  destruct (binary_call "inet_sum" [p; n] (fun r => Zmod.unsigned r = Z.of_N (cksum l)) mH
              initial p_funcs stack_lo stack_hi ret_addr R He He0 He4) as (k & final & r & Hk & Hp & Hr & HQ & Hm & Ho & Hlog & Hrdy);
    try assumption.
  - intros pick_sp kH t.
    eapply LeakageSemantics.weaken_call.
    + eapply (inet_sum_ok (pick_sp := pick_sp) (ext_spec := ext0) (ext_spec_ok := ext0_ok) (map.of_list fs_net) eq_refl
                p n l (emp True) kH t mH).
      split; [apply sep_emp_True_r; exact H2|auto].
    + cbv beta. intros k' t' m' rets (r & -> & Hm' & Ht & _ & Hr). split; [exact Ht|]. split; [exact Hm'|]. eauto.
  - exists m1, mH. auto.
  - unfold arg_regs_contain. cbn [List.length]. let a := eval vm_compute in (List.firstn 2 (reg_class.all reg_class.arg))
      in change (List.firstn 2 (reg_class.all reg_class.arg)) with a.
    unfold map.getmany_of_list. cbn [List.map]. rewrite Ha0, Ha1. reflexivity.
  - exists k, final, r. repeat (split; [assumption|]). split; [|split; [exact Ho|split; [exact Hlog|exact Hrdy] ] ].
    destruct Hm as (m3 & m4 & Hs3 & H3 & <-).
    assert (Hf : (ptsto_bytes p_funcs binary_net * mem_available stack_lo stack_hi * R * octets p l)%sep (getMem final))
      by (exists m3, mH; auto).
    ecancel_assumption.
Qed.

Theorem ip_ok_binary (initial : RM) (p_funcs stack_lo stack_hi ret_addr p : word) (l : list byte) (R : mem32 -> Prop) :
  (ptsto_bytes p_funcs binary_net * mem_available stack_lo stack_hi * octets p l * R)%sep (getMem initial) ->
  loaded initial p_funcs stack_lo stack_hi ret_addr "ip_ok" ->
  map.get (getRegs initial) 10 = Some p -> List.length l = 20%nat ->
  exists (k : nat) (final : RM) (r : word),
    steps k initial = Some final /\ getPc final = ret_addr /\
    map.get (getRegs final) 10 = Some r /\ Zmod.unsigned r = (if rfc_ok l then 1 else 0) /\
    (ptsto_bytes p_funcs binary_net * mem_available stack_lo stack_hi * octets p l * R)%sep (getMem final) /\
    map.only_differ (getRegs initial) reg_class.caller_saved (getRegs final) /\
    getLog final = getLog initial /\
    code_ready binary_net p_funcs stack_hi final.
Proof.
  intros Hmem (HX & Hpf & Hstk & Hstkm & Hpc & Hnpc & Hra & Hrm & Hsp & Hregs & Htr) Ha0 Hl.
  assert (Hs : (ptsto_bytes p_funcs binary_net * mem_available stack_lo stack_hi * R * octets p l)%sep (getMem initial))
    by ecancel_assumption.
  destruct Hs as (m1 & mH & Hms & H1 & H2).
  destruct entry_ip as (He & He0 & He4).
  destruct (binary_call "ip_ok" [p] (fun r => Zmod.unsigned r = (if rfc_ok l then 1 else 0)) mH
              initial p_funcs stack_lo stack_hi ret_addr R He He0 He4) as (k & final & r & Hk & Hp & Hr & HQ & Hm & Ho & Hlog & Hrdy);
    try assumption.
  - intros pick_sp kH t.
    eapply LeakageSemantics.weaken_call.
    + eapply (ip_ok_ok (pick_sp := pick_sp) (ext_spec := ext0) (ext_spec_ok := ext0_ok) (map.of_list fs_net) eq_refl).
      * eapply (inet_sum_ok (pick_sp := pick_sp) (ext_spec := ext0) (ext_spec_ok := ext0_ok) (map.of_list fs_net) eq_refl).
      * split; [apply (proj2 (sep_emp_True_r _ _)); exact H2|exact Hl].
    + cbv beta. intros k' t' m' rets (r & -> & Hm' & Ht & _ & Hr). split; [exact Ht|]. split; [exact Hm'|]. eauto.
  - exists m1, mH. auto.
  - unfold arg_regs_contain. cbn [List.length]. let a := eval vm_compute in (List.firstn 1 (reg_class.all reg_class.arg))
      in change (List.firstn 1 (reg_class.all reg_class.arg)) with a.
    unfold map.getmany_of_list. cbn [List.map]. rewrite Ha0. reflexivity.
  - exists k, final, r. repeat (split; [assumption|]). split; [|split; [exact Ho|split; [exact Hlog|exact Hrdy] ] ].
    destruct Hm as (m3 & m4 & Hs3 & H3 & <-).
    assert (Hf : (ptsto_bytes p_funcs binary_net * mem_available stack_lo stack_hi * R * octets p l)%sep (getMem final))
      by (exists m3, mH; auto).
    ecancel_assumption.
Qed.

(** État d'un nouvel appel : [m], où l'appelant a rechargé ra, a0, a1 et sauté à l'entrée de [f].  Mémoire, adresses exécutables, autres
    registres, journal et trace sont ceux de [m].  Les instructions de l'appelant ne sont pas modélisées. *)
Definition recall_net (f : string) (m : RM) (p_funcs ret_addr a0 a1 : word) : RM :=
  {| getRegs := map.put (map.put (map.put (getRegs m) RegisterNames.ra ret_addr) 10 a0) 11 a1;
     getPc := Zmod.add p_funcs (bits.of_Z 32 (entry f));
     getNextPc := Zmod.add (Zmod.add p_funcs (bits.of_Z 32 (entry f))) (bits.of_Z 32 4);
     getMem := getMem m;
     getXAddrs := getXAddrs m;
     getLog := getLog m;
     getTrace := getTrace m |}.

Lemma recall_net_loaded (f : string) (m : RM) (p_funcs stack_lo stack_hi ret_addr a0 a1 : word) :
  code_ready binary_net p_funcs stack_hi m ->
  Zmod.unsigned p_funcs mod 4 = 0 ->
  4 * req_stack_net <= Zmod.unsigned (Zmod.sub stack_hi stack_lo) ->
  Zmod.unsigned (Zmod.sub stack_hi stack_lo) mod 4 = 0 ->
  Zmod.unsigned ret_addr mod 4 = 0 ->
  loaded (recall_net f m p_funcs ret_addr a0 a1) p_funcs stack_lo stack_hi ret_addr f.
Proof.
  intros (HX & _ & Hsp & Hregs & Htr) Hpf Hstk Hstkm Hrm.
  unfold loaded, recall_net; cbn [getRegs getPc getNextPc getXAddrs getTrace].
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

Print Assumptions inet_sum_binary.
Print Assumptions ip_ok_binary.
Print Assumptions recall_net_loaded.
