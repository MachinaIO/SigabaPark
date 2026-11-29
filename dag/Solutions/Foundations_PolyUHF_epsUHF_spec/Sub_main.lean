import Definitions.Def_Foundations_Impl_PolyUHF
import Theorems.Thm_Foundations_PolyUHF_epsUHF_spec

open SigabaNeo Foundations

theorem solution (R : Registry) (K ℓ : ℕ) (hp : (2 ^ K - 1).Prime) :
    Spec (EpsUHF (PolyUHF.uhfParams K ℓ)) R (PolyUHF.uhfSubmission R K ℓ) := by
  have : Fact (2 ^ K - 1).Prime := ⟨hp⟩
  have hK := PolyUHF.two_le_of_prime hp
  have hH : ∀ k m, k.length = K → UHF.IsMsg (PolyHash.msgLens K ℓ) m →
      UHF.hash (PolyUHF.uhfImpl K ℓ) (UHF.boundParamsWord (PolyUHF.uhfParams K ℓ)) k m =
        PMF.pure (PolyHash.hashW K k m) := fun k m hk hm => PolyUHF.hash_uhf K ℓ hK k m hk hm
  refine ⟨fun (i : Fin 2) _ => ?_, ?_⟩
  · show (if i = 0 then UHF.DigestWellFormed (PolyUHF.uhfImpl K ℓ)
        (UHF.boundParamsWord (PolyUHF.uhfParams K ℓ)) (PolyUHF.uhfParams K ℓ).keyLen
        (PolyUHF.uhfParams K ℓ).digestLen (PolyUHF.uhfParams K ℓ).msgLens
      else UHF.EpsUHF (PolyUHF.uhfParams K ℓ) (PolyUHF.uhfImpl K ℓ))
    split_ifs
    · exact PolyHash.digestWF_of_hash _ _ _ _ _
        (fun k m => SigabaNeo.Lattices.Algo.length_encM _ _) hH
    · exact PolyHash.epsUHF_of_hash hK ℓ (PolyUHF.uhfParams K ℓ) rfl rfl rfl
        (PolyUHF.uhfImpl K ℓ) hH
  · show UHF.cost (PolyUHF.uhfImpl K ℓ) ≤ PolyUHF.N false (PolyUHF.uhfParams K ℓ) (ℓ * (K - 1))
    rw [PolyUHF.uhfImpl, PolyUHF.cost_impl]
