import Definitions.Def_Foundations_OkamotoPublicRouting

/-! Sample the representation at runtime and run the public continuation on
the two group elements. Its result is reunited with the private representation. -/
namespace Foundations.OkamotoPublicSample
open SigabaNeo Cslib ShamirRoot DLog OkamotoClockedInverter OkamotoPublicRouting SigmaShares
open MerkleBounds GQCost GQTape RSAHashWires RSAHashStages SchnorrM SchnorrM.SchnorrImpl
noncomputable def machine (P : ZpParams) (t : ℕ) (A : Machine) :=
  (seq (setup P t) (call P A)).M
theorem sample (P : ZpParams) [Fact P.q.Prime] (v : P.Valid) (t : ℕ) (A : Machine) (h : ZMod P.q) :
    (machine P t A).run (P.elt h.val)=(Okamoto.drawPair P.q t).bind fun ab =>
      let M := Okamoto.model P v h
      (A.run (pub (P.elt h.val) (M.vword (M.linear 0 ab)))).map fun z => encodeTuple [z,M.xword ab] := by
  change ((setup P t).M.andThenLin (call P A).M).run _=_
  rw [Machine.run_andThenLin,OkamotoClockedInverter.setup_run P v t h,PMF.bind_map]
  apply congrArg (PMF.bind _)
  funext ab
  apply private_call
  · exact ElGamalM.ElG.length_elt _
  · exact length_grp ..
  · rw [Okamoto.Verify.xlen P v h ab];unfold Okamoto.Commit.pairLen pairLen limbs2;omega
theorem uniform : ∃ K d : ℕ,∀ i : OkamotoClockedCost.Args,(machine i.P i.t i.F).cost≤K*(OkamotoClockedCost.size i+1)^d := by
  let z := OkamotoClockedCost.size
  have w : Poly z (fun i => i.P.width) := linear (by intro i;unfold z OkamotoClockedCost.size;omega)
  have t : Poly z (fun i => i.t) := linear (by intro i;unfold z OkamotoClockedCost.size;omega)
  have f : Poly z (fun i => i.F.cost) := linear (by intro i;unfold z OkamotoClockedCost.size;omega)
  have s : Poly z (fun i => Sw i.P) := w.of_le (fun i => Sw_le i.valid)
  have pair : Poly z (fun i => pairLen i.P) := by
    unfold pairLen limbs2;with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul
  have key : Poly z (fun i => keyLen i.P) := by
    unfold keyLen limbs2;with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul
  obtain ⟨K,e,hk⟩ := OkamotoClosedKey.uniform
  have kg := (((MerkleBounds.const K).mul (((w.add t).add (MerkleBounds.const 1)).pow e))).of_le (fun i => hk i.P i.t i.valid)
  have du : Poly z (fun i => (routeN i.P.width [] (tuple [.input,.input])).bound) := by
    apply wire w
    simp only [tuple,width,List.length_nil]
    with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul
  have start : Poly z (fun i => (setup i.P i.t).bound) := by
    apply sqStage du
    unfold first Carry.onFirstFactor SigmaParallel.stage limbs2
    with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul
  have routeP : Poly z (fun i => (splitKey i.P).bound) := by
    apply rt
    all_goals simp only [layout,tuple,firstField,secondField,width,bytes,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,
      List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some]
    all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul
  have carryP : Poly z (fun i => (first (OkamotoPublicRouting.bound i.P) (SigmaParallel.stage i.F)).bound) := by
    unfold first Carry.onFirstFactor SigmaParallel.stage OkamotoPublicRouting.bound limbs2
    with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul
  exact (sqStage start (sqStage routeP carryP)).of_le (fun i => Stage.cost _)
end Foundations.OkamotoPublicSample
