import Definitions.Def_Foundations_CramerShoup_ReductionDraw
import Definitions.Def_Foundations_CramerShoup_ExponentChain
import Definitions.Def_Foundations_CramerShoup_DecValue

/-! # Deriving the public key from a DDH challenge

The initializer parses the raw triple, samples the six secret exponents and hash
key, and computes the three public-key powers from the group word representing
the first coordinate. It preserves the secret key and the other two coordinates.
-/
namespace Foundations.CSM
open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo Cslib Turing
open SigabaNeo.Tape.Prog
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
variable (C : CramerShoup.Comp)

def ddhFields : Move (Nb C) :=
  (Move.read 3 0 (by decide) (by decide) (by decide)).seq <|
  (Move.takeWord 12 0 (by decide) C.P.width (by unfold Nb Sz; omega)).seq <|
  (Move.takeWord 13 0 (by decide) C.P.width (by unfold Nb Sz; omega)).seq <|
  (Move.takeWord 14 0 (by decide) C.P.width (by unfold Nb Sz; omega)).seq <|
  (Move.copy 16 3).seq <|
  (Move.write 16 13 (by decide)).seq <|
  (Move.write 16 14 (by decide)).seq <|
  (Move.read 4 3 (by decide) (by decide) (by decide)).seq <|
  (Move.read 5 3 (by decide) (by decide) (by decide)).seq <|
  (Move.read 6 3 (by decide) (by decide) (by decide)).seq <|
  (Move.read 7 3 (by decide) (by decide) (by decide)).seq <|
  (Move.read 8 3 (by decide) (by decide) (by decide)).seq <|
  (Move.read 9 3 (by decide) (by decide) (by decide)).seq <|
  (Move.read 10 3 (by decide) (by decide) (by decide)).seq <|
  (Move.write 1 30 (by decide)).seq <|
  (Move.literal 30 (C.P.elt 1)).seq <|
  (Move.write 1 30 (by decide)).seq <|
  (Move.write 1 12 (by decide)).seq <|
  (Move.write 1 5 (by decide)).seq <|
  (Move.write 1 6 (by decide)).seq <|
  (Move.write 1 7 (by decide)).seq <|
  (Move.write 1 8 (by decide)).seq <|
  (Move.write 1 9 (by decide)).seq <|
  (Move.write 1 10 (by decide)).seq <|
  (Move.write 1 4 (by decide)).seq <|
  (Move.write 1 16 (by decide))

def ddhArgs (u v w : List Bool) (r : CramerShoup.Rest) :=
  [[],C.P.elt 1,u,ex C r.σ,ex C r.τ,ex C r.σ₁,ex C r.τ₁,ex C r.σ₂,ex C r.τ₂,
   r.s,(st C r ++ encodeTuple [v,w])]

theorem run_ddhFields (u v w : List Bool) (r : CramerShoup.Rest)
    (hu : u.length = C.P.width) (hv : v.length = C.P.width) (hw : w.length = C.P.width)
    (hs : r.s.length = C.pH.keyLen) :
    ((ddhFields C).machine C).run (MultiTapeTM.frame (st C r) ++ (u ++ v ++ w)) =
      PMF.pure (encodeTuple (ddhArgs C u v w r)) := by
  have bw := width_le_Sz C
  have bk : C.pH.keyLen + C.P.width + 1 ≤ Sz C := by unfold Sz; omega
  have ht : (u ++ v ++ w).take C.P.width = u := by rw [List.append_assoc,← hu,List.take_left]
  have hd : (u ++ v ++ w).drop C.P.width = v ++ w := by rw [List.append_assoc,← hu,List.drop_left]
  have ht' : (v ++ w).take C.P.width = v := by rw [← hv,List.take_left]
  have hd' : (v ++ w).drop C.P.width = w := by rw [← hv,List.drop_left]
  have hlast : (u ++ (v ++ w)).drop (C.P.width + C.P.width) = w := by
    rw [← List.drop_drop,← List.append_assoc,hd,hd']
  have ht'' := List.take_of_length_le hw.le
  rw [Move.run_machine]
  · simp [ddhFields,Move.seq,Move.read,Move.takeWord,Move.write,Move.literal,Move.copy,
      inputStore,ddhArgs,st,encodeTuple_cons,encodeTuple_nil,peel_frame,peel_single,
      List.append_assoc, List.append_assoc u v w ▸ ht, List.append_assoc u v w ▸ hd,ht',hlast,ht'']
  · simp [st,encodeTuple_cons,encodeTuple_nil,ex,length_toBits,hu,hv,hw,hs,nn,Nb,W,DHM.DHImpl.W]
    omega
  · simp [ddhFields,Move.seq,Move.read,Move.takeWord,Move.write,Move.literal,Move.copy,inputStore,
      st,encodeTuple_cons,encodeTuple_nil,peel_frame,peel_single,List.append_assoc,
      List.append_assoc u v w ▸ ht,List.append_assoc u v w ▸ hd,ht',hlast,ht'',ex,length_toBits,
      length_elt,hu,hv,hw,hs,Nb,W,DHM.DHImpl.W] <;> omega

def ddhPublicPack : Route (Nb C) :=
  (Select.one (.inl 18)).seq <|
  (Select.one (.inl 11)).seq <|
  (Select.one (.inl 5)).seq <|
  (Select.one (.inl 3)).seq <|
  (Select.one (.inl 1)).seq <|
  (Route.copy 24 1).seq <|
  (Route.clear 1).seq <|
  (Route.write 1 24).seq <|
  (Select.one (.inl 19))

def ddhPubFields (xs : List (List Bool)) := [xs.getD 18 [],xs.getD 11 [],xs.getD 5 [],xs.getD 3 [],xs.getD 1 []]

theorem run_ddhPublicPack (xs : List (List Bool)) (hf : Fits C xs) (hl : xs.length = 20)
    (hp : (encodeTuple (ddhPubFields xs)).length ≤ Nb C) :
    ((ddhPublicPack C).machine C).run (encodeTuple xs) =
      PMF.pure (encodeTuple [encodeTuple (ddhPubFields xs),xs.getD 19 []]) := by
  rw [Route.run_machine_le C _ (fits_input C hf (by omega))]
  let s := inputStore (0 : Fin 42) (encodeTuple xs)
  change PMF.pure (run _ s 1) = _
  have h0 : s 0 = encodeTuple xs := by simp [s,inputStore]
  have h3 : s 3 = [] := by simp [s,inputStore]
  have h4 : s 4 = [] := by simp [s,inputStore]
  have h41 : s 41 = [] := by simp [s,inputStore]
  have h1 : s 1 = [] := by simp [s,inputStore]
  have hg (i : ℕ) (hi : i < 20) : Select.Good xs (Nb C) (.inl i) := by change i < xs.length; omega
  have hf' := fits_lt C hf
  simp only [ddhPublicPack,Route.seq,run_seq]
  rw [Select.run_one _ xs (.inl 18) (by simp [h0]) (by simp [h3]) (by simp [h4]) (by simp [h41]) hf' (hg _ (by decide))]
  rw [Select.run_one _ xs (.inl 11) (by simp [h0]) (by simp [h3]) (by simp [h4]) (by simp [h41]) hf' (hg _ (by decide))]
  rw [Select.run_one _ xs (.inl 5) (by simp [h0]) (by simp [h3]) (by simp [h4]) (by simp [h41]) hf' (hg _ (by decide))]
  rw [Select.run_one _ xs (.inl 3) (by simp [h0]) (by simp [h3]) (by simp [h4]) (by simp [h41]) hf' (hg _ (by decide))]
  rw [Select.run_one _ xs (.inl 1) (by simp [h0]) (by simp [h3]) (by simp [h4]) (by simp [h41]) hf' (hg _ (by decide))]
  simp only [Function.update_self,operand,Sum.elim_inl,h1,List.nil_append]
  rw [Route.run_copy 24 1 _ (x := encodeTuple (ddhPubFields xs)) (by simp [ddhPubFields,encodeTuple_cons,encodeTuple_nil,List.append_assoc])]
  simp only [Route.clear,run_prim,Prim.apply]
  rw [Route.run_write (o := 1) (i := 24) (by decide) _ [] (encodeTuple (ddhPubFields xs))
    (by simp) (by simp [ddhPubFields,encodeTuple_cons,encodeTuple_nil,List.append_assoc]) hp]
  rw [Select.run_one _ xs (.inl 19) (by simp [h0]) (by simp [h3]) (by simp [h4]) (by simp [h41]) hf' (hg _ (by decide))]
  simp [operand,encodeTuple_cons,encodeTuple_nil]

noncomputable def ddhPublic (t : ℕ) :=
  (reductionDraw C t).andThenLin (((ddhFields C).machine C).andThenLin
    ((chain_vq C).andThenLin ((ddhPublicPack C).machine C)))

theorem bounded_ddhPublic : Bounded ddhPublic := by
  apply Bounded.seq bounded_reductionDraw (Bounded.seq (bounded_route ddhFields ?_) (Bounded.seq bounded_chain_vq ?_))
  · intro C; simp only [ddhFields,Move.seq,Move.read,Move.takeWord,Move.copy,Move.write,Move.literal,Route.seq,Route.read,Route.copy,Route.write,Route.literal]; decide
  · refine ⟨KMX,4, fun C t => Route.cost C t _ ?_⟩
    simp [ddhPublicPack,Route.seq,Route.copy,Route.clear,Route.write,Select.weight_one,Select.opWeight]
end Foundations.CSM
