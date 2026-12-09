import Definitions.Def_Foundations_GQIDPassiveTape
import Definitions.Def_Foundations_GQCost
import Definitions.Def_Foundations_GQCheckedCost
import Definitions.Def_Foundations_GQIDImpl
/-! # Uniform sizes for the GQ identification stages and public transcript sampler -/
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
namespace Foundations.GQIDStageCost
open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo MerkleBounds SigmaShares
open GQIDVerifier GQTape RSAHashStages RSAHashWires ShamirRoot GQCost GQIDPassiveTape GQIDAlgorithms
structure Args where
  P : ℕ
  k : ℕ
  h : ℕ
  n : ℕ
  e : ℕ
  s : ℕ
def size (i : Args) := i.P+i.k+i.h+i.s
abbrev B := Poly size
abbrev W (i : Args) := i.k+1
private theorem coords : B Args.P ∧ B Args.k ∧ B W ∧ B Args.h ∧ B Args.s := by
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals apply linear;intro i;simp only [size,W];omega
private theorem simBound : B (fun i => (simulate i.k (W i) i.h i.s).bound) := by
  obtain ⟨C,d,b⟩ := GQCost.simP
  obtain ⟨_,k,w,h,s⟩ := coords
  exact ((MerkleBounds.const C).mul (((((k.add w).add h).add s).add (MerkleBounds.const 1)).pow d)).of_le
    (fun i => b ⟨i.k,W i,i.h,i.s⟩)
private theorem coins : B (fun i => (SigmaORView.coins i.h).bound) := by
  obtain ⟨_,_,_,h,_⟩ := coords
  exact (MerkleBounds.const _).mul ((((MerkleBounds.const 3).mul h).add (MerkleBounds.const 2)).pow 2)
local macro "gqWires" : tactic => `(tactic|
  (all_goals simp only [width,bytes,tuple,simArg,GQIDPassiveTape.reply,GQIDVerifier.emit,GQIDVerifier.verifyArg,GQIDAlgorithms.responseArg,GQIDVerifier.ks,List.length_replicate,firstField,secondField,limbs2,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,length_toBits]
   all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow))
theorem samplerBound : B (fun i => (sampler i.P i.k i.h i.n i.e i.s).bound) := by
  obtain ⟨p,k,w,h,s⟩ := coords
  unfold sampler
  apply sqStage (sv _ _ _ ?_ ?_ coins) (sqStage (sv _ _ _ ?_ ?_ simBound) (rt _ _ ?_ ?_))
  gqWires
private theorem frame (ks : List ℕ) : (layout ks).length=bytes ks := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    change ((LamportCanonU.framePat (List.replicate k none))++layout ks).length=_
    rw [List.length_append,LamportCanonU.frame_length,List.length_replicate,ih]
    simp [bytes];omega
private theorem checked {ks : Args → List ℕ} {bad : Args → List Bool}
    (sizeK : B (fun i => bytes (ks i))) (sizeB : B (fun i => (bad i).length)) :
    B (fun i => (SigmaPacket.machine (layout (ks i)) (bad i)).cost) := by
  obtain ⟨C,d,h⟩ := SigmaPacket.uniform
  exact ((MerkleBounds.const C).mul (((sizeK.add sizeB).add (MerkleBounds.const 1)).pow d)).of_le
    (fun i => by simpa only [frame] using h (layout (ks i)) (bad i))
theorem firstBound : B (fun i => (first i.P (W i) i.h).cost) := by
  obtain ⟨p,k,w,h,s⟩ := coords
  let core (i : Args) := seq (save [i.P,W i,W i] (.literal []) (SigmaORView.coins i.h))
    (route [i.h,i.P,W i,W i] emit)
  have c : B (fun i => (core i).bound) := by
    unfold core
    apply sqStage (sv _ _ _ ?_ ?_ coins) (rt _ _ ?_ ?_)
    gqWires
  let ks (i : Args) := [i.P,W i,W i]
  let bad (i : Args) := encodeTuple [List.replicate i.P false,toBits (W i) 0,toBits (W i) 0]
  have b : B (fun i => (SigmaPacket.machine (layout (ks i)) (bad i)).cost) := by
    apply checked
    · unfold ks;gqWires
    · simp only [bad,enc_len,List.map_cons,List.map_nil,List.length_replicate,length_toBits];gqWires
  exact (((MerkleBounds.const 500000).mul b).mul c).of_le fun i =>
    (Machine.cost_andThenLin_le_mul ..).trans (Nat.mul_le_mul_left _ (Stage.cost _))
private theorem commitBound : B (fun i => (commit i.k (W i) i.s).bound) := by
  obtain ⟨C,d,b⟩ := GQCost.commitP
  obtain ⟨_,k,w,h,s⟩ := coords
  exact ((MerkleBounds.const C).mul (((((k.add w).add h).add s).add (MerkleBounds.const 1)).pow d)).of_le
    (fun i => b ⟨i.k,W i,i.h,i.s⟩)
private theorem generateBound (lens : Args → List ℕ) (b : B (fun i => bytes (i.P::lens i))) :
    B (fun i => (generate i.P i.k i.n i.e i.s (lens i)).bound) := by
  obtain ⟨p,k,w,h,s⟩ := coords
  unfold generate
  apply sqStage (rt _ _ b ?_) commitBound
  gqWires
theorem honestStages :
    B (fun i => (generate i.P i.k i.n i.e i.s []).bound) ∧
    B (fun i => (generate i.P i.k i.n i.e i.s [W i]).bound) ∧
    B (fun i => (respond i.P (W i) i.h i.n).bound) := by
  obtain ⟨p,k,w,h,s⟩ := coords
  refine ⟨generateBound _ ?_,generateBound _ ?_,?_⟩
  · gqWires
  · gqWires
  · have wid : B (fun i => width (W i) [] (tuple [.input])) := by gqWires
    unfold respond
    apply sqStage (rt _ _ ?_ ?_) (sqStage (power_bound w h) (wire w wid))
    gqWires
private theorem pipeCost {F G : Args → Machine} (f : B (fun i => (F i).cost)) (g : B (fun i => (G i).cost)) :
    B (fun i => ((F i).andThenLin (G i)).cost) :=
  (((MerkleBounds.const 500000).mul f).mul g).of_le (fun i => Machine.cost_andThenLin_le_mul ..)
attribute [local irreducible] SigmaPacket.machine GQChecked.validator route GQIDVerifier.first generate respond sampler
theorem lastBound : B (fun i => (last i.P (W i) i.h i.n i.e).cost) := by
  obtain ⟨p,k,w,h,s⟩ := coords
  have sub : B (fun i => W i-i.h) := w.of_le (fun _ => Nat.sub_le ..)
  have c : B (fun i => (SigmaPacket.machine (layout (ks i.P (W i) i.h))
      (encodeTuple (fallback i.P (W i) i.h))).cost) := by
    apply checked
    · gqWires
    · simp only [fallback,SchnorrID.vstOf,enc_len,List.map_cons,List.map_nil,List.length_replicate,length_toBits]
      gqWires
  have r : B (fun i => (route (ks i.P (W i) i.h) (verifyArg (W i) i.h)).bound) := by
    apply rt; all_goals gqWires
  obtain ⟨K,d,V⟩ := GQCheckedCost.uniform
  have v := ((MerkleBounds.const K).mul ((w.add (MerkleBounds.const 1)).pow d)).of_le
    (f:=fun i => (GQChecked.validator (W i) i.n i.e).cost) (fun i => V ..)
  have rc : B (fun i => (route (ks i.P (W i) i.h) (verifyArg (W i) i.h)).M.cost) :=
    r.of_le (fun i => Stage.cost _)
  exact pipeCost c (pipeCost rc v)
attribute [local irreducible] GQIDVerifier.last
private theorem sumF (I : Impl ID.sig) : ID.cost I =
    (I.machine 0).cost+(I.machine 1).cost+(I.machine 2).cost+(I.machine 3).cost+(I.machine 4).cost :=
  Fin.sum_univ_five (fun j => (I.machine j).cost)
private theorem paid (p : ID.Params) (k h n e s : ℕ) :
    let i : Args := ⟨(ID.paramsWord p).length,k,h,n,e,s⟩
    ID.cost (GQIDImpl.impl p k h n e s) =
      (generate i.P k n e s []).M.cost+(generate i.P k n e s [W i]).M.cost+
      (first i.P (W i) h).cost+(respond i.P (W i) h n).M.cost+(last i.P (W i) h n e).cost := by
  intro i
  rw [sumF]
  simp only [GQIDImpl.impl,Matrix.cons_val,Fin.isValue,fixed_cost,i,W]
theorem uniform : ∃ K d : ℕ, ∀ (p : ID.Params) k h n e s,
    ID.cost (GQIDImpl.impl p k h n e s)+(sampler (ID.paramsWord p).length k h n e s).M.cost ≤
      K*((ID.paramsWord p).length+k+h+s+1)^d := by
  obtain ⟨g,a,b⟩ := honestStages
  obtain ⟨K,d,M⟩ := (((((g.add a).add firstBound).add b).add lastBound).add samplerBound)
  refine ⟨K,d,fun p k h n e s => ?_⟩
  let i : Args := ⟨(ID.paramsWord p).length,k,h,n,e,s⟩
  rw [paid]
  have st (a : Stage) := Stage.cost a
  have g0 := st (generate i.P k n e s [])
  have g1 := st (generate i.P k n e s [W i])
  have sg := st (respond i.P (W i) h n)
  have pub := st (sampler i.P k h n e s)
  have B := M i
  change (generate i.P k n e s []).bound+(generate i.P k n e s [W i]).bound+
    (first i.P (W i) h).cost+(respond i.P (W i) h n).bound+(last i.P (W i) h n e).cost+
    (sampler i.P k h n e s).bound≤_ at B
  exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right
    (Nat.add_le_add g0 g1) _) sg) (le_refl _)) pub).trans B
end Foundations.GQIDStageCost
