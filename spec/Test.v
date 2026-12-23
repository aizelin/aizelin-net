(* Vecteurs calculés dans Rocq, trames fautives, et axiomes des théorèmes principaux. *)
From Stdlib Require Import NArith List String Ascii Bool.
From Stdlib Require Import PeanoNat.
From AizelinNet Require Import Bytes Crc32 Checksum Frames Stack.
Import ListNotations.
Open Scope N_scope.

(* lecture d'une chaîne hexadécimale *)
Definition nib (c : ascii) : N := let n := N_of_ascii c in if n <? 58 then n - 48 else n - 87.
Fixpoint hex (s : string) : list byte :=
  match s with String a (String b r) => nb (16 * nib a + nib b) :: hex r | _ => [] end.
Definition txt (s : string) : list byte := map (fun c => nb (N_of_ascii c)) (list_ascii_of_string s).
Fixpoint set_nth (i : nat) (b : byte) (l : list byte) : list byte :=
  match l, i with [], _ => [] | _ :: r, O => b :: r | x :: r, S i => x :: set_nth i b r end.
(* change l'octet i puis recalcule la somme de trame : la faute n'est visible que des couches hautes *)
Definition forge (i : nat) (n : N) (f : list byte) : list byte :=
  add_fcs (firstn (List.length f - 4) (set_nth i (nb n) f)).
Definition refused (f : list byte) : bool := match dec_frame f with None => true | _ => false end.

(* CRC-32 : vecteurs connus *)
Example crc_check : crc32_tab (txt "123456789") = 0xCBF43926 /\ crc32 (txt "123456789") = 0xCBF43926.
Proof. split; vm_compute; reflexivity. Qed.
Example crc_empty : crc32 [] = 0. Proof. vm_compute. reflexivity. Qed.
Example table_1 : nth 1 table 0 = 0x77073096 /\ nth 255 table 0 = 0x2D02EF8D.
Proof. split; vm_compute; reflexivity. Qed.
Example residue : N.lxor (steps 32 ones) ones = 0x2144DF1C. Proof. vm_compute. reflexivity. Qed.

(* deux trames écrites en hexadécimal ; on vérifie ci-dessous leur analyse et leur réémission à l'identique, bourrage
   et somme de trame compris *)
Definition udp_frame : list byte := hex
  "020000000002020000000001080045000021c5b54000401161140a0000010a0000029c400007000d0bb868656c6c6f00000000000000000000000000c7781b1a".
Definition arp_frame : list byte := hex
  "ffffffffffff020000000001080600010800060400010200000000010a0000010000000000000a000003000000000000000000000000000000000000b0efaf2f".

Definition udp_hd : ip :=
  {| tos := 0; ident := 0xC5B5; df := true; ttl := 64; proto := 17; src := 0x0A000001; dst := 0x0A000002 |}.
Definition udp_msg : udp := {| sport := 40000; dport := 7; ucs := true; data := txt "hello" |}.
Example udp_parsed : dec_frame udp_frame = Some {| fdst := 0x020000000002; fsrc := 0x020000000001;
  fpkt := Udp udp_hd udp_msg; fpad := repeat x00 13 |}.
Proof. vm_compute. reflexivity. Qed.
Example udp_sent : send 0x020000000002 0x020000000001 (Udp udp_hd udp_msg) = udp_frame.
Proof. vm_compute. reflexivity. Qed.
Definition arp_msg : arp :=
  {| reply := false; sha := 0x020000000001; spa := 0x0A000001; tha := 0; tpa := 0x0A000003 |}.
Example arp_parsed : dec_frame arp_frame = Some {| fdst := 0xFFFFFFFFFFFF; fsrc := 0x020000000001;
  fpkt := Arp arp_msg; fpad := repeat x00 18 |}.
Proof. vm_compute. reflexivity. Qed.
Example arp_sent : send 0xFFFFFFFFFFFF 0x020000000001 (Arp arp_msg) = arp_frame.
Proof. vm_compute. reflexivity. Qed.

(* chacun des 512 bits de la trame, inversé seul, la fait refuser *)
Definition flip (i : nat) (f : list byte) : list byte :=
  set_nth (i / 8) (nb (N.lxor (bn (nth (i / 8) f x00)) (2 ^ N.of_nat (i mod 8)))) f.
Example every_bit_flip_refused : forallb (fun i => refused (flip i udp_frame)) (seq 0 512) = true.
Proof. vm_compute. reflexivity. Qed.

(* rafale de 32 bits : quatre octets consécutifs complémentés *)
Example burst_refused_32 : refused (fold_left (fun f i => set_nth i (nb (N.lxor (bn (nth i f x00)) 255)) f)
  [40; 41; 42; 43]%nat udp_frame) = true.
Proof. vm_compute. reflexivity. Qed.

(* témoin de [burst_refused] : ses hypothèses sont réunies sur la trame UDP, octets 40 à 43 complémentés *)
Example burst_refused_witness :
  dec_frame (fold_left (fun f i => set_nth i (nb (N.lxor (bn (nth i f x00)) 255)) f) [40; 41; 42; 43]%nat udp_frame) = None.
Proof.
  eapply (burst_refused udp_frame _ _ (repeat false 320 ++ repeat true 32 ++ repeat false 160) udp_parsed).
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - exists 320%nat, (repeat true 32), 160%nat. repeat split; [apply Nat.leb_le; reflexivity|now left].
Qed.
(* la borne est exacte : ce motif de 33 bits (le polynôme G, placé dans le bourrage) n'est pas détecté *)
Definition frame_33 : list byte := firstn 48 udp_frame ++ le 5 0x1DB710641 ++ skipn 53 udp_frame.
Example burst_33_accepted :
  bits frame_33 = xorl (bits udp_frame) (repeat false 384 ++ nbits 33 0x1DB710641 ++ repeat false 95)
  /\ nth 0 (nbits 33 0x1DB710641) false = true /\ nth 32 (nbits 33 0x1DB710641) false = true
  /\ frame_33 <> udp_frame /\ refused frame_33 = false.
Proof.
  repeat split; try (vm_compute; reflexivity).
  intros H. apply (f_equal (fun f => bn (nth 48 f x00))) in H. vm_compute in H. discriminate H.
Qed.

(* somme UDP : l'énoncé de [udp_sum_verifies], pour une fonction de somme quelconque *)
Definition sum_ok (f : N -> N -> udp -> N) : Prop := forall s d u,
  0 < f s d u < 65536 /\ rfc_ok (pseudo s d (8 + len (data u)) ++ udp_hdr u (f s d u) ++ data u) = true.
Example sum_ok_udp_sum : sum_ok udp_sum. Proof. exact udp_sum_verifies. Qed.
(* une constante et une somme sans pseudo-en-tête ne le satisfont pas *)
Example sum_constant_rejected : ~ sum_ok (fun _ _ _ => 1234).
Proof. intros H. destruct (H 0x0A000001 0x0A000002 udp_msg) as [_ E]. vm_compute in E. discriminate E. Qed.
Example sum_without_pseudo_rejected : ~ sum_ok (fun _ _ u => cksum (udp_hdr u 0 ++ data u)).
Proof. intros H. destruct (H 0x0A000001 0x0A000002 udp_msg) as [_ E]. vm_compute in E. discriminate E. Qed.
(* un résultat nul est émis 0xFFFF *)
Definition zero_msg : udp :=
  let u p := {| sport := p; dport := 0; ucs := true; data := [] |} in
  u (cksum (pseudo 0 0 8 ++ udp_hdr (u 0) 0)).
Example sum_zero_sent_ffff :
  cksum (pseudo 0 0 8 ++ udp_hdr zero_msg 0) = 0 /\ udp_sum 0 0 zero_msg = 65535.
Proof. split; vm_compute; reflexivity. Qed.

(* témoins de [udp_byte_error_refused] et [udp_bad_sum_refused] sur le segment de la trame UDP *)
Definition udp_seg : list byte := enc_udp 0x0A000001 0x0A000002 udp_msg.
Example udp_byte_witness : dec_udp 0x0A000001 0x0A000002 (firstn 8 udp_seg ++ nb 0x69 :: skipn 9 udp_seg) = None.
Proof.
  apply (udp_byte_error_refused _ _ (firstn 8 udp_seg) (skipn 9 udp_seg) (nb 0x68) (nb 0x69) udp_msg).
  - vm_compute. reflexivity.
  - reflexivity.
  - intros H. apply (f_equal bn) in H. vm_compute in H. discriminate H.
  - intros H. vm_compute in H. discriminate H.
Qed.
Example udp_bad_sum_witness :
  dec_udp 0x0A000001 0x0A000002 (udp_hdr udp_msg 1234 ++ data udp_msg) = None.
Proof.
  apply udp_bad_sum_refused; [intros H; vm_compute in H; discriminate H|vm_compute; reflexivity].
Qed.
(* limite : champ de somme mis à zéro (somme absente), donnée changée, FCS recalculée : la trame est acceptée *)
Example udp_zero_sum_accepts_change : refused (forge 42 0x69 (forge 41 0 (forge 40 0 udp_frame))) = false.
Proof. vm_compute. reflexivity. Qed.

(* fautes avec somme de trame recalculée ; le premier exemple montre que [forge] seul ne casse rien *)
Example forge_neutral : refused (forge 14 0x45 udp_frame) = false. Proof. vm_compute. reflexivity. Qed.
Example bad_ip_sum : refused (forge 24 0x62 udp_frame) = true. Proof. vm_compute. reflexivity. Qed.
Example bad_ttl_byte : refused (forge 22 63 udp_frame) = true. Proof. vm_compute. reflexivity. Qed.
Example bad_udp_sum : refused (forge 40 0x0C udp_frame) = true. Proof. vm_compute. reflexivity. Qed.
Example bad_udp_data : refused (forge 42 0x69 udp_frame) = true. Proof. vm_compute. reflexivity. Qed.
Example bad_ethertype : refused (forge 13 0x01 udp_frame) = true. Proof. vm_compute. reflexivity. Qed.
Example bad_arp_op : refused (forge 21 3 arp_frame) = true. Proof. vm_compute. reflexivity. Qed.
Example too_short : refused (add_fcs (firstn 59 udp_frame)) = true. Proof. vm_compute. reflexivity. Qed.
Example too_long_pad : refused (add_fcs (firstn 60 udp_frame ++ [x00])) = true. Proof. vm_compute. reflexivity. Qed.
(* en-têtes à la somme juste mais hors du périmètre : options (IHL 6), fragment, longueur trop grande *)
Definition ip_bytes (vihl tl flags : N) : list byte :=
  let h c := be 1 vihl ++ be 1 0 ++ be 2 tl ++ be 2 0 ++ be 2 flags ++ be 1 64 ++ be 1 17 ++ be 2 c
             ++ be 4 0x0A000001 ++ be 4 0x0A000002 in
  h (cksum (h 0)) ++ repeat x00 8.
Example ip_headers : map (fun l => match dec_ip l with None => true | _ => false end)
  [ip_bytes 0x45 28 0; ip_bytes 0x46 28 0; ip_bytes 0x45 28 0x2000; ip_bytes 0x45 28 1; ip_bytes 0x45 29 0; ip_bytes 0x45 19 0]
  = [false; true; true; true; true; true].
Proof. vm_compute. reflexivity. Qed.
(* un bourrage non nul est accepté et rendu visible, pas effacé *)
Example dirty_pad : option_map (fun f => nth 12 (fpad f) x00) (dec_frame (forge 59 0xAA udp_frame)) = Some (nb 0xAA).
Proof. vm_compute. reflexivity. Qed.

Print Assumptions crc32_poly.
Print Assumptions crc_spec_unique.
Print Assumptions crc32_tab_correct.
Print Assumptions burst_detected.
Print Assumptions single_bit_detected.
Print Assumptions ip_strict_vs_rfc.
Print Assumptions ip_bad_sum_refused.
Print Assumptions ip_wrong_field_refused.
Print Assumptions ip_byte_error_refused.
Print Assumptions dec_enc_frame.
Print Assumptions enc_dec_frame.
Print Assumptions burst_refused.
Print Assumptions byte_error_detected.
Print Assumptions dec_enc_udp.
Print Assumptions enc_dec_udp.
Print Assumptions dec_enc_ip.
Print Assumptions enc_dec_ip.
Print Assumptions dec_enc_arp.
Print Assumptions enc_dec_arp.
Print Assumptions dec_enc_eth.
Print Assumptions enc_dec_eth.
Print Assumptions udp_strict_vs_rfc.
Print Assumptions udp_sum_verifies.
Print Assumptions udp_emitted_verifies.
Print Assumptions udp_bad_sum_refused.
Print Assumptions udp_byte_error_refused.
