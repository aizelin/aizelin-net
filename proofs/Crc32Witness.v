(** Témoins de src/Crc32Code.v : exécution calculée du code source par l'interpréteur de bedrock2 ([eval_cmd]), sans les
    preuves de Crc32C.v : vecteur "123456789", tampon vide, tampon qui fait le tour des adresses, octet faux. *)
From Stdlib Require Import ZArith NArith List String.
Import ListNotations.
Require Import coqutil.Byte coqutil.Map.Interface coqutil.Map.OfListWord coqutil.Word.Bitwidth.
Require Import bedrock2.Syntax.
Require Import compiler.util.Common.
Require compiler.ExprImp coqutil.Map.SortedListString.
From AizelinNet Require Import Bytes Crc32 Test Machine.
From AizelinNet Require Crc32Code.
From Stdlib Require Import Zmod.Bits.
Local Open Scope Z_scope. Local Open Scope list_scope. Local Open Scope string_scope.

Definition locs32 : map.map string (bits 32) := SortedListString.map _.

(** Résultat de [crc32] sur [l] placé à l'adresse [a] : (valeur rendue, mémoire inchangée). *)
Definition exec_crc (a : Z) (l : list byte) : option (Z * bool) :=
  let m : mem32 := map.of_list_word_at (bits.of_Z 32 a) l in
  let st : locs32 := map.put (map.put map.empty "p" (bits.of_Z 32 a)) "n" (bits.of_Z 32 (Z.of_nat (List.length l))) in
  match ExprImp.eval_cmd (mem := mem32) (locals := locs32) map.empty 1000 st m (snd Crc32Code.crc32) with
  | Success (st', m') =>
      match map.get st' "r" with
      | Some r => Some (Zmod.unsigned r,
          forallb (fun i => match map.get m' (bits.of_Z 32 (a + Z.of_nat i)), nth_error l i with
                            | Some x, Some y => Byte.eqb x y | _, _ => false end) (seq 0 (List.length l)))
      | None => None
      end
  | Failure _ => None
  end.

Example crc_vecteur : exec_crc 4097 (txt "123456789") = Some (0xCBF43926, true).
Proof. vm_compute. reflexivity. Qed.
Example crc_vide : exec_crc 4096 [] = Some (0, true).
Proof. vm_compute. reflexivity. Qed.
(** Tampon à cheval sur la fin de l'espace d'adresses : mêmes octets, même résultat. *)
Example crc_tour : exec_crc (2 ^ 32 - 4) (txt "123456789") = Some (0xCBF43926, true).
Proof. vm_compute. reflexivity. Qed.
(** Un octet faux : autre valeur, exécution menée à son terme. *)
Example crc_faux : exec_crc 4097 (txt "123456780") = Some (0xB2288182, true).
Proof. vm_compute. reflexivity. Qed.

Print Assumptions crc_vecteur.
Print Assumptions crc_vide.
Print Assumptions crc_tour.
Print Assumptions crc_faux.
