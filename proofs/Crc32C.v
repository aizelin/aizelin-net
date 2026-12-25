(** Conformité de src/Crc32Code.v à spec/Crc32.v, pour tout tampon dont la longueur tient dans un mot, mémoire inchangée. *)
Require Import bedrock2.LeakageWeakestPrecondition bedrock2.LeakageLoops.
Require Import bedrock2.Semantics bedrock2.LeakageSemantics bedrock2.FE310CSemantics.
Require Import coqutil.Map.Interface coqutil.Map.Properties bedrock2.Map.Separation bedrock2.Map.SeparationLogic.
Require Import bedrock2.LeakageProgramLogic bedrock2.Scalars bedrock2.Array.
Require Import coqutil.Word.Bitwidth coqutil.Word.Properties coqutil.Byte.
From Stdlib Require Import String NArith ZArith List Lia Bool PeanoNat.
Import ListNotations.
From AizelinNet Require Import Bytes Crc32 Crc32Lemmas ChecksumC Tactics.
From AizelinNet Require Crc32Code.
From Stdlib Require Import Zmod.Bits.
Local Open Scope string_scope. Local Open Scope list_scope. Local Open Scope Z_scope.

Local Notation word := (bits 32).
Local Notation W z := (bits.of_Z 32 z).
(** [l] en mémoire à partir de [a]. *)
Local Notation octets a l := (array ptsto (W 1) a l).

#[local] Opaque Crc32.steps Crc32.step0 Crc32.run Bytes.bits.

Section Code.
  Context {mem : map.map word byte} {mem_ok : map.ok mem} {locals : map.map string word} {locals_ok : map.ok locals}.
  Context {ext_spec : ExtSpec} {ext_spec_ok : ext_spec.ok ext_spec} {pick_sp : PickSp}.
  Import LeakageProgramLogic.Coercions.

  (** Lecture de l'octet d'indice [length l1], pour tout indice d'un mot. *)
  Lemma load_octet (p : word) l1 x l2 R (m : mem) :
    (octets p (l1 ++ x :: l2) * R)%sep m -> Z.of_nat (length l1) < 2 ^ 32 ->
    Memory.load Syntax.access_size.one m (Zmod.add p (W (Z.of_nat (length l1)))) = Some (W (byte.unsigned x)).
  Proof.
    intros Hm Hl.
    assert (Hi : Zmod.unsigned (W (Z.of_nat (length l1))) = Z.of_nat (length l1)) by (apply w_long; lia).
    assert (Hlt : Zmod.unsigned (W (Z.of_nat (length l1))) < Z.of_nat (length (l1 ++ x :: l2))).
    { rewrite Hi, length_app. cbn [List.length]. lia. }
    pose proof (bytearray_index_inbounds (mem := mem) (l1 ++ x :: l2) p (W (Z.of_nat (length l1))) Hlt) as E.
    cbv zeta in E; seprewrite_in E Hm.
    assert (Ex : hd (byte.of_Z 0) (skipn (Z.to_nat (Zmod.unsigned (W (Z.of_nat (length l1))))) (l1 ++ x :: l2)) = x).
    { rewrite Hi, Nat2Z.id, skipn_app, skipn_all, Nat.sub_diag. reflexivity. }
    rewrite <- Ex at 1. eapply load_one_of_sep. ecancel_assumption.
  Qed.

  Global Instance spec_of_crc32 : spec_of "crc32" :=
    fnspec! "crc32" (p n : word) / (l : list byte) R ~> r,
    { requires k0 tr m := m =* octets p l * R /\ Z.of_nat (length l) = Zmod.unsigned n;
      ensures K T M := M = m /\ T = tr /\ (exists k', K = k' ++ k0) /\ Zmod.unsigned r = Z.of_N (Crc32.crc32 l) }.

  Definition loc4 (p n c i : word) : locals := map.put (map.put (map.put (map.put map.empty "p" p) "n" n) "c" c) "i" i.
  (** Égalité de deux environnements : comparer variable par variable. *)
  Ltac locs :=
    repeat match goal with z := _ |- context [?y] => constr_eq z y; unfold z end;
    unfold loc4; apply map.map_ext; intros key; rewrite ?map.get_put_dec, ?map.get_empty;
    repeat match goal with |- context [String.eqb ?a ?k] => is_var k; destruct (String.eqb_spec a k) as [<-|] end;
    cbn [String.eqb Ascii.eqb Bool.eqb]; try reflexivity; try congruence.

  Lemma crc32_ok : program_logic_goal_for_function! Crc32Code.crc32.
  Proof.
    repeat straightline.
    match goal with Hx : sep _ _ _ |- _ => rename Hx into Hm end.
    match goal with Hx : Z.of_nat (List.length l) = _ |- _ => rename Hx into Hlen end.
    assert (Hmax : Z.of_nat (List.length l) < 2 ^ 32).
    { rewrite Hlen. apply (bits.unsigned_range n). lia. }
    assert (En : n = W (Z.of_nat (List.length l))) by (rewrite Hlen; symmetry; apply Zmod.of_Z_unsigned).
    eapply LeakageLoops.wp_while.
    exists nat, lt, (fun v K T M L => exists k : nat,
      v = (List.length l - k)%nat /\ (k <= List.length l)%nat /\ M = m /\ T = tr /\ (exists k', K = k' ++ k0) /\
      exists c : word, Zmod.unsigned c = Z.of_N (Crc32.run ones (Bytes.bits (firstn k l))) /\
        L = loc4 (Zmod.add p (W (Z.of_nat k))) (W (Z.of_nat (List.length l - k))) c (W 0)).
    split; [apply Wf_nat.lt_wf|]. split.
    { exists (List.length l), 0%nat. rewrite Nat.sub_0_r.
      split; [reflexivity|]. split; [lia|]. split; [reflexivity|]. split; [reflexivity|].
      split; [close_trace|]. exists (W 0xFFFFFFFF).
      split; [cbn [firstn]; rewrite run_nil; reflexivity|].
      change (W (Z.of_nat 0)) with (@Zmod.zero (2 ^ 32)). rewrite Zmod.add_0_r, <- En. reflexivity. }
    intros v K T M L (k & Ev & Hk & EM & ET & (kk & EK) & acc & Hs & EL). subst v M T K L.
    assert (Hn : Zmod.unsigned (W (Z.of_nat (List.length l - k))) = Z.of_nat (List.length l - k)) by (apply w_long; lia).
    unfold loc4. eexists. eexists. split; [ev|].
    split; intros Hb; rewrite Hn in Hb.
    - (* un octet de plus *)
      destruct (skipn k l) as [|x r] eqn:Er; apply (f_equal (@List.length byte)) in Er as Elen;
        rewrite length_skipn in Elen; cbn [List.length] in Elen; [lia|]. clear Elen.
      assert (El : l = firstn k l ++ x :: r) by (rewrite <- Er; symmetry; apply firstn_skipn).
      assert (Ek : List.length (firstn k l) = k) by (rewrite length_firstn; lia).
      assert (E1 : firstn (k + 1) l = firstn k l ++ [x]).
      { rewrite El at 1. rewrite firstn_app, Ek.
        rewrite (firstn_all2 (firstn k l)) by (rewrite Ek; lia).
        replace (k + 1 - k)%nat with 1%nat by lia. reflexivity. }
      assert (Lx : Memory.load Syntax.access_size.one m (Zmod.add p (W (Z.of_nat k))) = Some (W (byte.unsigned x))).
      { rewrite <- Ek at 1. apply (load_octet p (firstn k l) x r R); [rewrite <- El; exact Hm | lia]. }
      set (y := N.lxor (Crc32.run ones (Bytes.bits (firstn k l))) (bn x)).
      run.
      eapply LeakageLoops.wp_while.
      exists nat, lt, (fun v K T M L => exists j : nat,
        v = (8 - j)%nat /\ (j <= 8)%nat /\ M = m /\ T = tr /\ (exists k', K = k' ++ k0) /\
        exists c : word, Zmod.unsigned c = Z.of_N (steps j y) /\
          L = loc4 (Zmod.add p (W (Z.of_nat k))) (W (Z.of_nat (List.length l - k))) c (W (Z.of_nat (8 - j)))).
      split; [apply Wf_nat.lt_wf|]. split.
      { exists 8%nat, 0%nat. split; [reflexivity|]. split; [lia|]. split; [reflexivity|]. split; [reflexivity|].
        split; [close_trace|]. exists (Zmod.xor acc (W (byte.unsigned x))).
        split; [rewrite steps_O; unfold y; apply w_xor; [exact Hs|apply w_bas]|]. locs. }
      intros v K T M L (j & Ev & Hj & EM & ET & (kj & EK) & c2 & Hc & EL). subst v M T K L.
      unfold loc4. eexists. eexists. split; [ev|].
      split; intros Hi; rewrite w_long in Hi by lia.
      + (* un bit de plus *)
        run.
        exists (8 - (j + 1))%nat. split; [|lia].
        exists (j + 1)%nat. split; [reflexivity|]. split; [lia|]. split; [reflexivity|]. split; [reflexivity|].
        split; [close_trace|].
        exists (Zmod.xor (Semantics.sru c2 (W 1)) (Zmod.and (W 0xEDB88320) (Zmod.sub (W 0) (Zmod.and c2 (W 1))))).
        split; [rewrite Nat.add_1_r, steps_S; apply w_pas; exact Hc|].
        replace (Z.of_nat (8 - (j + 1))) with (Z.of_nat (8 - j) - 1) by lia. rewrite <- w_moins by lia. locs.
      + (* octet fini *)
        assert (j = 8%nat) by lia. subst j. change (W (Z.of_nat (8 - 8))) with (W 0) in *.
        run.
        exists (List.length l - (k + 1))%nat. split; [|lia].
        exists (k + 1)%nat. split; [reflexivity|]. split; [lia|]. split; [reflexivity|]. split; [reflexivity|].
        split; [close_trace|]. exists c2. split; [rewrite E1, run_snoc; exact Hc|].
        replace (Z.of_nat (List.length l - (k + 1))) with (Z.of_nat (List.length l - k) - 1) by lia.
        rewrite <- w_moins by lia.
        replace (Zmod.add p (W (Z.of_nat (k + 1)))) with (Zmod.add (Zmod.add p (W (Z.of_nat k))) (W 1)).
        { locs. }
        rewrite Nat2Z.inj_add, Zmod.of_Z_add. change (W (Z.of_nat 1)) with (W 1). ring.
    - (* fin du tampon *)
      rewrite firstn_all2 in Hs by lia.
      run. ret. eexists. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [close_trace|].
      unfold Crc32.crc32. apply w_xor; [exact Hs|reflexivity].
  Qed.
End Code.

Print Assumptions crc32_ok.
