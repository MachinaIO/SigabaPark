import Definitions.Def_Foundations_BlockMACPackage

/-! # Correctness for a dynamic-key evaluator with framed deterministic output -/
namespace Foundations.BlockMACPackageCorrect
open SigabaNeo Cslib
abbrev W := List Bool
theorem correct (p : MAC.Params) (b : W) (M : Machine) (hd : M.Deterministic) (f : W → W → W)
    (law : ∀ k m : W,k.length=p.keyLen → MAC.IsMsg p m → M.run (encodeTuple [b,k,m])=PMF.pure (encodeTuple [f k m])) :
    MAC.Correct p (BlockMACPackage.impl p b M hd) := by
  intro k m hk hm
  obtain ⟨hs,hv⟩ := BlockMACPackage.laws p b M hd k m hk hm
  rw [law k m hk hm] at hs hv
  unfold MAC.honestLaw
  rw [hs,PMF.pure_map,PMF.pure_bind,hv]
  simp
end Foundations.BlockMACPackageCorrect
