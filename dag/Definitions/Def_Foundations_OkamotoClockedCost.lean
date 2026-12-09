import Definitions.Def_Foundations_OkamotoCollisionCost
import Definitions.Def_Foundations_OkamotoClockedInverter

namespace Foundations.OkamotoClockedCost
open SigabaNeo DLog OkamotoClockedInverter SigmaShares RSAHashStages RSAHashWires GQTape ShamirRoot
open SchnorrM SchnorrM.SchnorrImpl GQCost MerkleBounds OkamotoCollisionTape
structure Args where
  P : ZpParams
  valid : P.Valid
  t : ℕ
  F : Machine
def size (i : Args) := i.P.width+i.t+i.F.cost
theorem uniform : ∃ C d : ℕ,∀ i : Args,(stage i.P i.valid i.t i.F).M.cost≤C*(size i+1)^d := by
  have w : Poly size (fun i => i.P.width) := linear (by intro i;unfold size;omega)
  have t : Poly size Args.t := linear (by intro i;unfold size;omega)
  have f : Poly size (fun i => i.F.cost) := linear (by intro i;unfold size;omega)
  have s : Poly size (fun i => Sw i.P) := w.of_le (fun i => Sw_le i.valid)
  have pair : Poly size (fun i => pairLen i.P) := by
    unfold pairLen limbs2;with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul
  have key : Poly size (fun i => keyLen i.P) := by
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
  obtain ⟨V,m,hv⟩ := SigmaReplayFixedWidth.uniform
  have norm := (((MerkleBounds.const V).mul (((pair.add f).add (MerkleBounds.const 1)).pow m))).of_le (fun i => hv (pairLen i.P) i.F)
  have marked : Poly size (fun i => (fork i.P i.F).bound) := by
    apply sv
    case ha => exact norm
    all_goals simp only [width,bytes,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil]
    all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul
  have router : Poly size (fun i => (route [pairLen i.P,keyLen i.P,i.P.width] (factors i.P)).bound) := by
    apply rt
    all_goals simp only [factors,tuple,firstField,secondField,width,bytes,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil]
    all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul
  obtain ⟨U,u,hu⟩ := OkamotoCollisionCost.uniform
  have solveCost := (((MerkleBounds.const U).mul ((w.add (MerkleBounds.const 1)).pow u))).of_le (fun i => hu i.P i.valid)
  have chain {a b : Args → Machine} (ha : Poly size (fun i => (a i).cost)) (hb : Poly size (fun i => (b i).cost)) :
      Poly size (fun i => ((a i).andThenLin (b i)).cost) :=
    (((MerkleBounds.const 500000).mul ha).mul hb).of_le (fun i => Machine.cost_andThenLin_le_mul ..)
  exact chain (start.of_le (fun _ => Stage.cost _)) (chain (marked.of_le (fun _ => Stage.cost _))
    (chain (router.of_le (fun _ => Stage.cost _)) solveCost))
end Foundations.OkamotoClockedCost
