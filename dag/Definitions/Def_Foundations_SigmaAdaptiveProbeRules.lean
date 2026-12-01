import Definitions.Def_Foundations_SigmaOrRawCount
import Definitions.Def_Foundations_IDHostFields
namespace Foundations.SigmaAdaptiveProbeRules
open SigabaNeo MerkleBounds ShamirRoot
theorem decode {I : Type} {z n : I → ℕ} (s : Poly z n) :
    Poly z (fun i => (LamportPostU.unpack (n i)).cost) := by
  have lin (k l : ℕ) : Poly z (fun i => k*n i+l) := ((MerkleBounds.const k).mul s).add (MerkleBounds.const l)
  exact
    ((MerkleBounds.const GGMHM.KM).mul ((((((s.add (lin 4 1)).add (lin 11 1)).add (lin 4 1)).add ((MerkleBounds.const 2).mul (lin 5 2))).add (MerkleBounds.const 2)).pow 2)).of_le
      (fun i => LamportPostU.unpack_cost (n i))
theorem count {I : Type} {z n r : I → ℕ} (l : Poly z n) (b : Poly z r) :
    Poly z (fun i => (SigmaOrRawCount.stage (n i) (r i)).M.cost) := by
  obtain ⟨M,m,hm⟩ := SigmaOrRawCount.uniform
  exact (((MerkleBounds.const M).mul (((l.add b).add (MerkleBounds.const 1)).pow m))).of_le (fun i => hm (n i) (r i))
end Foundations.SigmaAdaptiveProbeRules
