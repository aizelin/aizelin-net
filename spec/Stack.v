(* Trame complète : Ethernet II portant ARP ou UDP sur IPv4, bourrage compris. *)
From Stdlib Require Import ZArith NArith List Lia Bool ZifyBool ZifyNat ZifyN.
From Stdlib Require Import PeanoNat.
From AizelinNet Require Import Bytes Crc32 Checksum Frames.
Import ListNotations.
Open Scope N_scope.
Ltac Zify.zify_post_hook ::= Z.to_euclidean_division_equations.

Inductive packet := Arp (a : arp) | Udp (h : ip) (u : udp).
(* [fpad] : octets ajoutés pour atteindre 46 octets de charge.  L'émetteur met des zéros ; le récepteur les rend tels
   quels, sans les interpréter, pour que rien de la trame ne soit perdu en silence. *)
Record frame := { fdst : N; fsrc : N; fpkt : packet; fpad : list byte }.

Definition enc_packet (p : packet) : list byte :=
  match p with Arp a => enc_arp a | Udp h u => enc_ip h (enc_udp (src h) (dst h) u) end.
Definition ptype (p : packet) : N := match p with Arp _ => 0x0806 | Udp _ _ => 0x0800 end.
Definition wf_packet (p : packet) : Prop :=
  match p with
  | Arp a => wf_arp a
  | Udp h u => wf_ip h (enc_udp (src h) (dst h) u) /\ proto h = 17 /\ wf_udp u
  end.
Definition wf_frame (f : frame) : Prop :=
  fdst f < 2 ^ 48 /\ fsrc f < 2 ^ 48 /\ wf_packet (fpkt f) /\ (length (enc_packet (fpkt f)) <= 1500)%nat
  /\ length (fpad f) = (46 - length (enc_packet (fpkt f)))%nat.

Definition enc_frame (f : frame) : list byte :=
  enc_eth {| mdst := fdst f; msrc := fsrc f; etype := ptype (fpkt f); body := enc_packet (fpkt f) ++ fpad f |}.
Definition dec_packet (t : N) (l : list byte) : option (packet * list byte) :=
  if t =? 0x0806 then let* (a, r) := dec_arp l in Some (Arp a, r)
  else if t =? 0x0800 then
    let* (h, p, r) := dec_ip l in
    let* _ := guard (proto h =? 17) in
    let* u := dec_udp (src h) (dst h) p in Some (Udp h u, r)
  else None.
Definition dec_frame (b : list byte) : option frame :=
  let* e := dec_eth b in
  let* (p, r) := dec_packet (etype e) (body e) in
  let* _ := guard (length r =? 46 - (length (body e) - length r))%nat in
  Some {| fdst := mdst e; fsrc := msrc e; fpkt := p; fpad := r |}.

Lemma dec_enc_packet p r : wf_packet p -> dec_packet (ptype p) (enc_packet p ++ r) = Some (p, r).
Proof.
  destruct p as [a|h u]; cbn [wf_packet ptype enc_packet]; intros W; unfold dec_packet.
  - change (0x0806 =? 0x0806) with true. cbv iota. now rewrite dec_enc_arp.
  - change (0x0800 =? 0x0806) with false. change (0x0800 =? 0x0800) with true. cbv iota.
    destruct W as (W & P & U). rewrite dec_enc_ip by exact W. rewrite P. cbn [N.eqb Pos.eqb guard].
    now rewrite dec_enc_udp.
Qed.
Lemma enc_dec_packet t l p r : dec_packet t l = Some (p, r) -> wf_packet p /\ t = ptype p /\ l = enc_packet p ++ r.
Proof.
  unfold dec_packet. destruct (N.eqb_spec t 0x0806) as [->|_].
  - destruct (dec_arp l) as [[a s]|] eqn:E; [|discriminate]. intros [= <- <-].
    apply enc_dec_arp in E as [W ->]. auto.
  - destruct (N.eqb_spec t 0x0800) as [->|_]; [|discriminate].
    destruct (dec_ip l) as [[[h q] s]|] eqn:E; [|discriminate].
    destruct (guard (proto h =? 17)) eqn:G; [|discriminate]. apply guard_inv, N.eqb_eq in G.
    destruct (dec_udp (src h) (dst h) q) as [w|] eqn:D; [|discriminate]. intros [= <- <-].
    apply enc_dec_ip in E as [W ->]. apply enc_dec_udp in D as [V <-]. cbn. auto.
Qed.

(* sens 1 : analyser ce qui a été encodé rend la trame *)
Theorem dec_enc_frame f : wf_frame f -> dec_frame (enc_frame f) = Some f.
Proof.
  destruct f as [d s p r]. unfold wf_frame. cbn [fdst fsrc fpkt fpad]. intros (D & S & W & L & R).
  unfold dec_frame, enc_frame. cbn [fdst fsrc fpkt fpad].
  assert (T : 1536 <= ptype p < 65536) by (destruct p; cbn; lia).
  rewrite dec_enc_eth.
  2:{ unfold wf_eth. cbn [mdst msrc etype body]. rewrite length_app. lia. }
  cbn [mdst msrc etype body]. rewrite dec_enc_packet by exact W.
  rewrite guard_true; [reflexivity|]. apply Nat.eqb_eq. rewrite length_app. lia.
Qed.
(* sens 2 : toute trame acceptée est exactement l'encodage de ce qui a été rendu, bourrage compris *)
Theorem enc_dec_frame b f : dec_frame b = Some f -> wf_frame f /\ enc_frame f = b.
Proof.
  unfold dec_frame. destruct (dec_eth b) as [[d s t l]|] eqn:E; [|discriminate].
  apply enc_dec_eth in E as [W <-]. cbn [mdst msrc etype body].
  destruct (dec_packet t l) as [[p r]|] eqn:P; [|discriminate].
  destruct (guard _) eqn:G; [|discriminate]. apply guard_inv, Nat.eqb_eq in G. intros [= <-].
  apply enc_dec_packet in P as (V & -> & ->). unfold wf_eth in W. cbn [mdst msrc etype body] in W.
  rewrite length_app in *. split; [|reflexivity].
  unfold wf_frame. cbn [fdst fsrc fpkt fpad]. repeat split; try tauto; lia.
Qed.

(* trame émise : bourrage de zéros *)
Definition send (d s : N) (p : packet) : list byte :=
  enc_frame {| fdst := d; fsrc := s; fpkt := p; fpad := repeat x00 (46 - length (enc_packet p)) |}.
Corollary dec_send d s p : d < 2 ^ 48 -> s < 2 ^ 48 -> wf_packet p -> (length (enc_packet p) <= 1500)%nat ->
  dec_frame (send d s p) = Some {| fdst := d; fsrc := s; fpkt := p; fpad := repeat x00 (46 - length (enc_packet p)) |}.
Proof.
  intros. apply dec_enc_frame. unfold wf_frame. cbn [fdst fsrc fpkt fpad]. rewrite repeat_length. auto.
Qed.

(* une rafale d'erreurs d'au plus 32 bits dans une trame acceptée la fait refuser *)
Theorem burst_refused b b' f e :
  dec_frame b = Some f -> length e = length (bits b) -> bits b' = xorl (bits b) e -> burst e -> dec_frame b' = None.
Proof.
  intros H L X B. assert (F : fcs_ok b = true).
  { apply enc_dec_frame in H as [_ <-]. unfold enc_frame, enc_eth. apply fcs_ok_add. }
  unfold dec_frame, dec_eth. now rewrite (burst_detected b b' e F L X B).
Qed.
