(** Conformité de src/ChecksumCode.v à spec/Checksum.v, pour tout tampon d'au plus 131074 octets, mémoire inchangée. *)
Require Import bedrock2.LeakageWeakestPrecondition bedrock2.LeakageLoops.
Require Import bedrock2.Semantics bedrock2.LeakageSemantics bedrock2.FE310CSemantics.
Require Import coqutil.Map.Interface coqutil.Map.Properties bedrock2.Map.Separation bedrock2.Map.SeparationLogic.
Require Import bedrock2.LeakageProgramLogic bedrock2.Scalars bedrock2.Array.
Require Import coqutil.Word.Bitwidth coqutil.Word.Properties coqutil.Byte.
From Stdlib Require Import String NArith ZArith List Lia Bool PeanoNat.
Import ListNotations.
From AizelinNet Require Import Bytes Checksum ChecksumCode Tactics.
From Stdlib Require Import Zmod.Bits.
Local Open Scope string_scope. Local Open Scope list_scope. Local Open Scope Z_scope.

Local Notation word := (bits 32).
Local Notation W z := (bits.of_Z 32 z).
(** [l] en mémoire à partir de [a]. *)
Local Notation octets a l := (array ptsto (W 1) a l).

(** Longueur maximale : au-delà, l'accumulateur de 32 bits peut déborder. *)
Definition max_len : Z := 131074.

(** * Arithmétique *)
Lemma psum_bound l : (psum l <= 65535 * N.of_nat (Nat.div2 (S (length l))))%N.
Proof.
  induction l as [|x|x y r IH] using pair_ind.
  - cbn. lia.
  - pose proof (bn_lt x). cbn [psum length Nat.div2]. lia.
  - pose proof (bn_lt x). pose proof (bn_lt y). cbn [psum length]. 
    change (Nat.div2 (S (S (S (length r))))) with (S (Nat.div2 (S (length r)))). lia.
Qed.

Lemma psum_32 l : Z.of_nat (length l) <= max_len -> 0 <= Z.of_N (psum l) < 2 ^ 32.
Proof.
  intros H. unfold max_len in H. pose proof (psum_bound l) as B.
  assert (Z.of_nat (Nat.div2 (S (length l))) <= 65537).
  { pose proof (Nat.div2_odd (S (length l))) as E. apply (f_equal Z.of_nat) in E. lia. }
  change (2 ^ 32) with 4294967296. lia.
Qed.

Definition repli (s : Z) : Z := s mod 65536 + s / 65536.

Lemma repli2 l : 0 <= Z.of_N (psum l) < 2 ^ 32 -> repli (repli (Z.of_N (psum l))) = Z.of_N (wsum l).
Proof.
  intros H. destruct (wsum_spec l) as (A & B & C). change (2 ^ 32) with 4294967296 in H.
  assert (B' : Z.of_N (wsum l) mod 65535 = Z.of_N (psum l) mod 65535).
  { change 65535 with (Z.of_N 65535). rewrite <- !N2Z.inj_mod. f_equal. exact B. }
  assert (A' : 0 <= Z.of_N (wsum l) <= 65535) by lia.
  assert (C' : Z.of_N (wsum l) = 0 <-> Z.of_N (psum l) = 0) by lia.
  clear A B C. revert H B' A' C'. generalize (Z.of_N (psum l)) (Z.of_N (wsum l)). unfold repli. intros s w.
  Z.to_euclidean_division_equations. lia.
Qed.

Lemma hd_skipn_nth {A} (d : A) i l : hd d (skipn i l) = nth i l d.
Proof. revert l. induction i; intros [|a l]; cbn; auto. Qed.

(** * Mots *)
Lemma byte_range (b : byte) : 0 <= byte.unsigned b < 256.
Proof. apply byte.unsigned_range. Qed.
Lemma byte_bn (b : byte) : byte.unsigned b = Z.of_N (bn b).
Proof. reflexivity. Qed.

(** Une comparaison vaut 1 ou 0. *)
Lemma cond_nz (c : bool) : Zmod.unsigned (if c then (Zmod.one : word) else Zmod.zero) <> 0 -> c = true.
Proof. destruct c; [reflexivity|]. intros H. exfalso. apply H. reflexivity. Qed.
Lemma cond_z (c : bool) : Zmod.unsigned (if c then (Zmod.one : word) else Zmod.zero) = 0 -> c = false.
Proof. destruct c; [|reflexivity]. vm_compute. discriminate. Qed.

(** Un repli des retenues sur un mot. *)
Lemma w_repli (s : word) :
  Zmod.unsigned (Zmod.add (Zmod.and s (W 65535)) (Semantics.sru s (W 16))) = repli (Zmod.unsigned s).
Proof.
  pose proof (bits.unsigned_range s ltac:(lia)) as H. change (2 ^ 32) with 4294967296 in H.
  assert (A : Zmod.unsigned (Zmod.and s (W 65535)) = Zmod.unsigned s mod 65536).
  { rewrite bits.unsigned_and, bits.unsigned_of_Z. change (65535 mod 2 ^ 32) with (Z.ones 16).
    rewrite Z.land_ones by lia. reflexivity. }
  assert (B : Zmod.unsigned (Semantics.sru s (W 16)) = Zmod.unsigned s / 65536).
  { rewrite unsigned_sru_shamtZ by lia. rewrite Z.shiftr_div_pow2 by lia. reflexivity. }
  rewrite Zmod.unsigned_add, A, B. change (2 ^ 32) with 4294967296. unfold repli.
  apply Z.mod_small. Z.to_euclidean_division_equations. lia.
Qed.

(** Fin de la fonction : deux replis puis complément. *)
Definition w_repli1 (s : word) : word := Zmod.add (Zmod.and s (W 65535)) (Semantics.sru s (W 16)).
Lemma w_fin (s : word) l : Zmod.unsigned s = Z.of_N (psum l) -> 0 <= Z.of_N (psum l) < 2 ^ 32 ->
  Zmod.unsigned (Zmod.sub (W 65535)
    (Zmod.add (Zmod.and (w_repli1 s) (W 65535)) (Semantics.sru (w_repli1 s) (W 16)))) = Z.of_N (cksum l).
Proof.
  intros H B. rewrite Zmod.unsigned_sub, w_repli. unfold w_repli1. rewrite w_repli, H, repli2 by exact B.
  destruct (wsum_spec l) as (A & _ & _). change (Zmod.unsigned (W 65535)) with 65535.
  change (2 ^ 32) with 4294967296. unfold cksum. rewrite Z.mod_small by lia. lia.
Qed.

(** [apply w_fin] après lecture de la forme du but : sur un code sans les deux replis, l'unification directe ne finit pas. *)
Ltac fin_replis :=
  lazymatch goal with
  | |- Zmod.unsigned (Zmod.sub _ (Zmod.add (Zmod.and (Zmod.add (Zmod.and ?s _) (Zmod.sru ?s _)) _) _)) = _ => apply (w_fin s)
  | _ => fail "deux replis attendus"
  end.

(** [b * 256]. *)
Lemma w_haut (b : byte) : Zmod.unsigned (Semantics.slu (W (byte.unsigned b)) (W 8)) = 256 * Z.of_N (bn b).
Proof.
  pose proof (byte.unsigned_range b) as H.
  rewrite unsigned_slu_shamtZ by lia. rewrite bits.unsigned_of_Z, Z.shiftl_mul_pow2 by lia.
  change (2 ^ 32) with 4294967296. change (2 ^ 8) with 256.
  rewrite (Z.mod_small (byte.unsigned b)) by lia. rewrite Z.mod_small by lia. rewrite byte_bn. lia.
Qed.
Lemma w_bas (b : byte) : Zmod.unsigned (W (byte.unsigned b)) = Z.of_N (bn b).
Proof.
  pose proof (byte.unsigned_range b) as H. rewrite bits.unsigned_of_Z. change (2 ^ 32) with 4294967296.
  rewrite Z.mod_small by lia. apply byte_bn.
Qed.
Lemma w_add (a b : word) x y : Zmod.unsigned a = x -> Zmod.unsigned b = y -> 0 <= x + y < 2 ^ 32 ->
  Zmod.unsigned (Zmod.add a b) = x + y.
Proof. intros <- <- H. rewrite Zmod.unsigned_add. apply Z.mod_small. exact H. Qed.
Lemma w_nat (k : nat) : Z.of_nat k <= max_len -> Zmod.unsigned (W (Z.of_nat k)) = Z.of_nat k.
Proof.
  unfold max_len. intros H. rewrite bits.unsigned_of_Z. change (2 ^ 32) with 4294967296. apply Z.mod_small. lia.
Qed.

(** Évaluation d'une expression (variables locales et lectures d'un octet connues). *)
Ltac ev :=
  repeat match goal with x := _ |- context [?y] => constr_eq x y; unfold x end;
  cbv [LeakageWeakestPrecondition.dexpr LeakageWeakestPrecondition.expr LeakageWeakestPrecondition.expr_body
       LeakageWeakestPrecondition.get LeakageWeakestPrecondition.literal LeakageWeakestPrecondition.load dlet.dlet];
  cbn [Semantics.interp_binop];
  repeat first
    [ eexists; split; [rewrite ?map.get_put_diff, ?map.get_put_same by congruence; reflexivity|]
    | eexists; split; [eassumption|] ];
  split; reflexivity.
Ltac run := repeat first [ straightline | eexists; eexists; split; [solve [ev]|] ].

(** Résultat de la fonction : lecture de la variable de retour. *)
Ltac ret := eexists; split;
  [repeat match goal with z := _ |- context [?y] => constr_eq z y; unfold z end; apply map.get_put_same|].

Section Code.
  Context {mem : map.map word byte} {mem_ok : map.ok mem} {locals : map.map string word} {locals_ok : map.ok locals}.
  Context {ext_spec : ExtSpec} {ext_spec_ok : ext_spec.ok ext_spec} {pick_sp : PickSp}.
  Import LeakageProgramLogic.Coercions.

  Lemma load_byte (p : word) l1 x l2 R (m : mem) :
    (octets p (l1 ++ x :: l2) * R)%sep m -> Z.of_nat (length l1) <= max_len ->
    Memory.load Syntax.access_size.one m (Zmod.add p (W (Z.of_nat (length l1)))) = Some (W (byte.unsigned x)).
  Proof.
    intros Hm Hl.
    assert (Hi : Zmod.unsigned (W (Z.of_nat (length l1))) = Z.of_nat (length l1)) by (apply w_nat; lia).
    assert (Hlt : Zmod.unsigned (W (Z.of_nat (length l1))) < Z.of_nat (length (l1 ++ x :: l2))).
    { rewrite Hi, length_app. cbn [List.length]. lia. }
    assert (Ex : nth (Z.to_nat (Zmod.unsigned (W (Z.of_nat (length l1))))) (l1 ++ x :: l2) Byte.x00 = x).
    { rewrite Hi, Nat2Z.id. apply List.nth_middle. }
    pose proof (bytearray_index_inbounds (mem := mem) (l1 ++ x :: l2) p (W (Z.of_nat (length l1))) Hlt) as E.
    cbv zeta in E; seprewrite_in E Hm.
    rewrite <- Ex. rewrite <- hd_skipn_nth with (d := Byte.x00).
    assert (Hd : forall i, hd (byte.of_Z 0) (skipn i (l1 ++ x :: l2)) = hd Byte.x00 (skipn i (l1 ++ x :: l2))).
    { intros i. destruct (skipn i _); reflexivity. }
    rewrite <- Hd.
    eapply load_one_of_sep. ecancel_assumption.
  Qed.

  Global Instance spec_of_inet_sum : spec_of "inet_sum" :=
    fnspec! "inet_sum" (p n : word) / (l : list byte) R ~> r,
    { requires k0 tr m := m =* octets p l * R /\ Z.of_nat (length l) = Zmod.unsigned n /\ Zmod.unsigned n <= max_len;
      ensures K T M := M = m /\ T = tr /\ (exists k', K = k' ++ k0) /\ Zmod.unsigned r = Z.of_N (cksum l) }.

  Definition loc (p n s : word) : locals := map.put (map.put (map.put map.empty "p" p) "n" n) "s" s.

  Lemma inet_sum_ok : program_logic_goal_for_function! inet_sum.
  Proof.
    repeat straightline.
    match goal with Hx : sep _ _ _ |- _ => rename Hx into Hm end.
    match goal with Hx : Z.of_nat (List.length l) = _ |- _ => rename Hx into Hlen end.
    assert (Hmax : Z.of_nat (List.length l) <= max_len) by lia.
    assert (En : n = W (Z.of_nat (List.length l))) by (rewrite Hlen; symmetry; apply Zmod.of_Z_unsigned).
    eapply LeakageLoops.wp_while.
    exists nat, lt, (fun v K T M L => exists k : nat,
      v = (List.length l - k)%nat /\ Nat.even k = true /\ (k <= List.length l)%nat /\ M = m /\ T = tr /\
      (exists k', K = k' ++ k0) /\
      exists s : word, Zmod.unsigned s = Z.of_N (psum (firstn k l)) /\
        L = loc (Zmod.add p (W (Z.of_nat k))) (W (Z.of_nat (List.length l - k))) s).
    split; [apply Wf_nat.lt_wf|]. split.
    { exists (List.length l), 0%nat. rewrite Nat.sub_0_r.
      split; [reflexivity|]. split; [reflexivity|]. split; [lia|]. split; [reflexivity|]. split; [reflexivity|].
      split; [close_trace|]. exists (W 0). split; [reflexivity|].
      change (W (Z.of_nat 0)) with (@Zmod.zero (2 ^ 32)). rewrite Zmod.add_0_r, <- En. reflexivity. }
    intros v K T M L (k & Ev & He & Hk & EM & ET & (kk & EK) & acc & Hs & EL). subst v M T K L.
    assert (Hn : Zmod.unsigned (W (Z.of_nat (List.length l - k))) = Z.of_nat (List.length l - k)) by (apply w_nat; lia).
    eexists. eexists. split.
    { unfold loc.
      cbv [LeakageWeakestPrecondition.dexpr LeakageWeakestPrecondition.expr LeakageWeakestPrecondition.expr_body
           LeakageWeakestPrecondition.get LeakageWeakestPrecondition.literal dlet.dlet].
      eexists. split; [rewrite ?map.get_put_diff, ?map.get_put_same by congruence; reflexivity|]. split; reflexivity. }
    split; intros Hb.
    - (* encore au moins deux octets *)
      assert (H2 : (k + 2 <= List.length l)%nat).
      { apply cond_nz, Z.ltb_lt in Hb. rewrite Hn in Hb.
        change (Zmod.unsigned (W 1)) with 1 in Hb. lia. }
      destruct (skipn k l) as [|x [|y r]] eqn:Er; apply (f_equal (@List.length byte)) in Er as Elen;
        rewrite length_skipn in Elen; cbn [List.length] in Elen; try lia.
      clear Elen.
      assert (El : l = firstn k l ++ x :: y :: r) by (rewrite <- Er; symmetry; apply firstn_skipn).
      assert (Ek : List.length (firstn k l) = k) by (rewrite length_firstn; lia).
      assert (E2 : firstn (k + 2) l = firstn k l ++ [x; y]).
      { rewrite El at 1. rewrite firstn_app, Ek.
        rewrite (firstn_all2 (firstn k l)) by (rewrite Ek; lia).
        replace (k + 2 - k)%nat with 2%nat by lia. reflexivity. }
      assert (Lx : Memory.load Syntax.access_size.one m (Zmod.add p (W (Z.of_nat k))) = Some (W (byte.unsigned x))).
      { rewrite <- Ek at 1. apply (load_byte p (firstn k l) x (y :: r) R); [rewrite <- El; exact Hm | lia]. }
      assert (Ly : Memory.load Syntax.access_size.one m (Zmod.add (Zmod.add p (W (Z.of_nat k))) (W 1))
                   = Some (W (byte.unsigned y))).
      { replace (Zmod.add (Zmod.add p (W (Z.of_nat k))) (W 1))
          with (Zmod.add p (W (Z.of_nat (List.length (firstn k l ++ [x]))))).
        { apply (load_byte p (firstn k l ++ [x]) y r R); [rewrite <- app_assoc; cbn [app]; rewrite <- El; exact Hm
          | rewrite length_app; cbn [List.length]; lia]. }
        rewrite length_app, Ek. cbn [List.length]. rewrite Nat2Z.inj_add, Zmod.of_Z_add.
        change (W (Z.of_nat 1)) with (W 1). ring. }
      assert (Hs2 : Z.of_N (psum (firstn (k + 2) l)) = Zmod.unsigned acc + (256 * Z.of_N (bn x) + Z.of_N (bn y))).
      { rewrite E2, psum_app, Hs.
        - cbn [psum]. lia.
        - rewrite Ek. apply Nat.even_spec. exact He. }
      assert (Hr2 : 0 <= Z.of_N (psum (firstn (k + 2) l)) < 2 ^ 32).
      { apply psum_32. rewrite length_firstn. lia. }
      unfold loc. run.
      exists (List.length l - (k + 2))%nat. split; [|lia].
      exists (k + 2)%nat. split; [reflexivity|]. split; [rewrite Nat.even_add, He; reflexivity|].
      split; [lia|]. split; [reflexivity|]. split; [reflexivity|]. split; [close_trace|].
      exists (Zmod.add acc (Zmod.add (Semantics.slu (W (byte.unsigned x)) (W 8)) (W (byte.unsigned y)))). split.
      { rewrite Hs2. pose proof (bn_lt x). pose proof (bn_lt y).
        apply w_add; [reflexivity| |rewrite <- Hs2; apply psum_32; rewrite length_firstn; lia].
        apply w_add; [apply w_haut|apply w_bas|change (2 ^ 32) with 4294967296; lia]. }
      repeat match goal with z := _ |- context [?y] => constr_eq z y; unfold z end.
      apply map.map_ext. intros key. rewrite ?map.get_put_dec, ?map.get_empty.
      destruct (String.eqb_spec "n" key) as [<-|Nn]; [|destruct (String.eqb_spec "p" key) as [<-|Np];
        [|destruct (String.eqb_spec "s" key) as [<-|Ns]; reflexivity]]; cbn [String.eqb Ascii.eqb Bool.eqb];
        f_equal.
      + apply Zmod.unsigned_inj. rewrite Zmod.unsigned_sub, Hn. change (Zmod.unsigned (W 2)) with 2.
        rewrite (w_nat (List.length l - (k + 2))) by lia. change (2 ^ 32) with 4294967296.
        unfold max_len in Hmax. rewrite Z.mod_small by lia. lia.
      + rewrite Nat2Z.inj_add, Zmod.of_Z_add. change (W (Z.of_nat 2)) with (W 2). ring.
    - (* sortie de boucle : 0 ou 1 octet *)
      assert (H1' : (List.length l - k <= 1)%nat).
      { apply cond_z, Z.ltb_ge in Hb. rewrite Hn in Hb. change (Zmod.unsigned (W 1)) with 1 in Hb. lia. }
      unfold loc. eexists. eexists. split; [ev|].
      split; intros Hc.
      + assert (Elen : List.length (skipn k l) = 1%nat).
        { rewrite length_skipn. rewrite Hn in Hc. lia. }
        destruct (skipn k l) as [|x [|y r]] eqn:Er; cbn [List.length] in Elen; try lia. clear Elen.
        assert (El : l = firstn k l ++ [x]) by (rewrite <- Er; symmetry; apply firstn_skipn).
        assert (Ek : List.length (firstn k l) = k) by (rewrite length_firstn; lia).
        assert (Lx : Memory.load Syntax.access_size.one m (Zmod.add p (W (Z.of_nat k))) = Some (W (byte.unsigned x))).
        { rewrite <- Ek at 1. apply (load_byte p (firstn k l) x [] R); [rewrite <- El; exact Hm | lia]. }
        assert (Hs2 : Z.of_N (psum l) = Zmod.unsigned acc + 256 * Z.of_N (bn x)).
        { rewrite El at 1. rewrite psum_app, Hs.
          - cbn [psum]. lia.
          - rewrite Ek. apply Nat.even_spec. exact He. }
        assert (Hr2 : 0 <= Z.of_N (psum l) < 2 ^ 32) by (apply psum_32; lia).
        run.
        ret. eexists. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [close_trace|].
        fin_replis; [|apply psum_32; lia]. rewrite Hs2.
        apply w_add; [reflexivity|apply w_haut|rewrite <- Hs2; apply psum_32; lia].
      + assert (Ef : firstn k l = l).
        { apply firstn_all2. rewrite Hn in Hc. lia. }
        rewrite Ef in Hs. run.
        ret. eexists. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [close_trace|].
        fin_replis; [exact Hs|apply psum_32; lia].
  Qed.

  Global Instance spec_of_ip_ok : spec_of "ip_ok" :=
    fnspec! "ip_ok" (p : word) / (l : list byte) R ~> ok,
    { requires k0 tr m := m =* octets p l * R /\ List.length l = 20%nat;
      ensures K T M := M = m /\ T = tr /\ (exists k', K = k' ++ k0) /\ Zmod.unsigned ok = (if rfc_ok l then 1 else 0) }.

  Lemma ip_ok_ok : program_logic_goal_for_function! ip_ok.
  Proof.
    repeat straightline.
    eexists. eexists. split.
    { cbv [LeakageWeakestPrecondition.dexprs list_map list_map_body]. ev. }
    straightline_call.
    { split; [eassumption|]. unfold max_len. change (Zmod.unsigned (W 20)) with 20.
      split; [|lia]. match goal with Hl : _ = 20%nat |- _ => rewrite Hl end. reflexivity. }
    run.
    match goal with Hr : Zmod.unsigned _ = Z.of_N (cksum l) |- _ => rename Hr into Hc end.
    ret. cbv [list_map list_map_body]. eexists. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [close_trace|].
    destruct (wsum_spec l) as (A & _ & _). unfold rfc_ok. unfold cksum in Hc.
    cbn [Semantics.interp_binop].
    match goal with |- context [Zmod.eqb ?c ?z] => destruct (Zmod.eqb_spec c z) as [Ex|Nx] end;
      destruct (N.eqb_spec (wsum l) 65535) as [e|e]; try reflexivity; exfalso.
    - rewrite Ex in Hc. change (Zmod.unsigned (W 0)) with 0 in Hc. lia.
    - apply Nx, Zmod.unsigned_inj. rewrite Hc. change (Zmod.unsigned (W 0)) with 0. lia.
  Qed.
End Code.
