import Definitions.Def_Foundations_Impl_PolyUHF
import Theorems.Thm_Foundations_PolyUHF_epsPUF_spec

open SigabaNeo Foundations

theorem solution (R : Registry) (K ℓ : ℕ) (hp : (2 ^ K - 1).Prime) :
    Spec (EpsPUF (PolyUHF.pufParams K ℓ)) R (PolyUHF.pufSubmission R K ℓ) := by
  have : Fact (2 ^ K - 1).Prime := ⟨hp⟩
  have hK := PolyUHF.two_le_of_prime hp
  have hH : ∀ k m, k.length = 2 * K → UHF.IsMsg (PolyHash.msgLens K ℓ) m →
      UHF.hash (PolyUHF.pufImpl K ℓ) (UHF.boundParamsWord (PolyUHF.pufParams K ℓ)) k m =
        PMF.pure (PolyHash.pufW K k m) := fun k m hk hm => PolyUHF.hash_puf K ℓ hK k m hk hm
  refine ⟨fun (i : Fin 2) _ => ?_, ?_⟩
  · show (if i = 0 then UHF.DigestWellFormed (PolyUHF.pufImpl K ℓ)
        (UHF.boundParamsWord (PolyUHF.pufParams K ℓ)) (PolyUHF.pufParams K ℓ).keyLen
        (PolyUHF.pufParams K ℓ).digestLen (PolyUHF.pufParams K ℓ).msgLens
      else UHF.EpsPUF (PolyUHF.pufParams K ℓ) (PolyUHF.pufImpl K ℓ))
    split_ifs
    · exact PolyHash.digestWF_of_hash _ _ _ _ _
        (fun k m => SigabaNeo.Lattices.Algo.length_encM _ _) hH
    · exact PolyHash.epsPUF_of_hash hK ℓ (PolyUHF.pufParams K ℓ) rfl rfl rfl
        (PolyUHF.pufImpl K ℓ) hH
  · show UHF.cost (PolyUHF.pufImpl K ℓ) ≤ PolyUHF.N true (PolyUHF.pufParams K ℓ) (ℓ * (K - 1))
    rw [PolyUHF.pufImpl, PolyUHF.cost_impl]
