import Definitions.Def_Foundations_OkamotoHostSample

namespace Foundations.OkamotoHostStartPrice
open SigabaNeo DLog ShamirRoot MerkleBounds SigmaShares OkamotoClockedInverter OkamotoPublicRouting
open OkamotoHostKeys
open GQTape GQCost RSAHashStages RSAHashWires SchnorrM SchnorrM.SchnorrImpl
structure Args where
  P : ZpParams
  valid : P.Valid
  t : ℕ
def size (i : Args) := i.P.width+i.t
theorem uniform : Poly size (fun i => (setupKey i.P i.t).M.cost) := by
  have w : Poly size (fun i => i.P.width) := linear (by intro i;unfold size;omega)
  have t : Poly size Args.t := linear (by intro i;unfold size;omega)
  have s : Poly size (fun i => Sw i.P) := w.of_le (fun i => Sw_le i.valid)
  have pair : Poly size (fun i => pairLen i.P) := by
    unfold pairLen limbs2;with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul
  have keyP : Poly size (fun i => keyLen i.P) := by
    unfold keyLen limbs2;with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul
  obtain ⟨K,e,hk⟩ := OkamotoClosedKey.uniform
  have kg := (((MerkleBounds.const K).mul (((w.add t).add (MerkleBounds.const 1)).pow e))).of_le (fun i => hk i.P i.t i.valid)
  have du : Poly size (fun i => (routeN i.P.width [] (tuple [.input,.input])).bound) := by
    apply wire w
    simp only [tuple,width,List.length_nil]
    with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul
  have start : Poly size (fun i => (setup i.P i.t).bound) := by
    apply sqStage du
    unfold first Carry.onFirstFactor SigmaParallel.stage limbs2
    with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul
  have routeP : Poly size (fun i => (splitKey i.P).bound) := by
    apply rt
    all_goals simp only [layout,tuple,firstField,secondField,width,bytes,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,
      List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some]
    all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul
  exact (sqStage start routeP).of_le (fun i => (setupKey i.P i.t).cost)
end Foundations.OkamotoHostStartPrice
