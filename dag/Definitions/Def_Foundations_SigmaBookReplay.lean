import Definitions.Def_Foundations_SigmaReplayClosedSplice

/-! Boneh–Shoup, Definition 19.9, p. 797. Given the saved prefix of
transition coins and the verifier challenges strictly before the marked
query, replenish both tapes independently. The inputs include the transition
coin consumed in reaching the query. No coin after that point is retained. -/
namespace Foundations.SigmaBookReplay
open SigabaNeo Cslib ElGamalM GGMHM GQTape ShamirRoot RSAHashWires RSAHashStages SigmaShares MerkleBounds GQCost
abbrev W := List Bool
structure Lengths where
  coinsBefore : ℕ
  challengesBefore : ℕ
  coinsAfter : ℕ
  challengesAfter : ℕ
def before (i : Lengths) := i.coinsBefore+i.challengesBefore
def after (i : Lengths) := i.coinsAfter+i.challengesAfter
def routeExpr (i : Lengths) := tuple [
  .cat (.take i.coinsBefore (.reg 1)) (.take i.coinsAfter (.reg 0)),
  .cat (.drop i.coinsBefore (.reg 1)) (.drop i.coinsAfter (.reg 0))]
noncomputable def sampler (i : Lengths) :=
  seq (SigmaReplayClosedSplice.draw (after i) (before i)) (route [after i,before i] (routeExpr i))
noncomputable def refreshed (i : Lengths) (bits prior : W) :=
  (uniformWord i.coinsAfter).bind fun c => (uniformWord i.challengesAfter).map fun v =>
    encodeTuple [bits++c,prior++v]
theorem execution (i : Lengths) (bits prior : W) (hb : bits.length=i.coinsBefore)
    (hp : prior.length=i.challengesBefore) :
    (sampler i).M.run (bits++prior)=refreshed i bits prior := by
  have len : (bits++prior).length=before i := by simp [hb,hp,before]
  rw [sampler,seq,Machine.run_andThenLin,SigmaReplayClosedSplice.draw_run _ _ _ len,PMF.bind_map]
  unfold after refreshed
  rw [show uniformWord (i.coinsAfter+i.challengesAfter)=_ from BitString.uniformList_add _ _,PMF.bind_bind]
  apply Probability.PMF.bind_congr_on_support
  intro c hc
  rw [PMF.bind_map,←PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro v hv
  have cl := BitString.length_of_mem_support_uniformList hc
  have vl := BitString.length_of_mem_support_uniformList hv
  have e := route_run [after i,before i] (routeExpr i) [c++v,bits++prior] (by simp [after,cl,vl,len])
  apply e.trans
  rw [routeExpr,eval_tuple]
  simp [eval,←hb,←cl]
def size (i : Lengths) := before i+after i
theorem uniform : ∃ K d : ℕ,∀ i,(sampler i).M.cost≤K*(size i+1)^d := by
  have a : Poly size after := linear (by intro i; unfold size;omega)
  have b : Poly size before := linear (by intro i; unfold size;omega)
  have c : Poly size Lengths.coinsBefore := linear (by intro i; unfold size before;omega)
  have f : Poly size Lengths.coinsAfter := linear (by intro i; unfold size after;omega)
  have coins : Poly size (fun i => (SigmaORView.coins (after i)).M.cost) :=
    (((MerkleBounds.const KM).mul ((((MerkleBounds.const 3).mul a).add (MerkleBounds.const 2)).pow 2))).of_le
      (fun i => Stage.cost _)
  have carry : Poly size (fun i => (Carry.onFirst (SigmaORView.coins (after i)).M (2*before i+2)).cost) := by
    apply Poly.of_le _ (fun i => Carry.cost_onFirst_le ..)
    unfold Carry.onFirstFactor
    with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul
  have prep : Poly size (fun i => width (before i) [] (tuple [.literal [],.input])) := by
    simp only [width,tuple,List.length_nil]
    with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul
  have draw : Poly size (fun i => (SigmaReplayClosedSplice.draw (after i) (before i)).bound) := sqStage (wire b prep) carry
  have routeP : Poly size (fun i => (route [after i,before i] (routeExpr i)).bound) := by
    apply rt
    all_goals simp only [routeExpr,tuple,width,bytes,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,
      List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]
    all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul
    all_goals first | exact c.of_le (fun _ => min_le_left ..) | exact f.of_le (fun _ => min_le_left ..) | exact b.of_le (fun _ => Nat.sub_le ..) | exact a.of_le (fun _ => Nat.sub_le ..)
  exact (sqStage draw routeP).of_le (fun i => Stage.cost (sampler i))
end Foundations.SigmaBookReplay
