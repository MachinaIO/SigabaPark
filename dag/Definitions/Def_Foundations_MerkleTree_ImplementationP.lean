import Definitions.Def_Foundations_MerkleTree_VerifyP
import Definitions.Def_Foundations_MerkleTree_MachineBoundsP
/-! # The Merkle ADS implementation from four explicit machines -/
namespace Foundations.MerkleTree.MTU
open SigabaNeo SigabaNeo.Tape Cslib Turing MTI MTL MTQ MTS MTP GGMHM
variable (q : Params) (k secBits : ℕ)
noncomputable def implementation (implh : Impl CRHash.sig)  : Impl ADS.sig where
  machine a :=
    if a = ADS.Alg.setup then (setMT q k secBits).andThenLin (implh.machine CRHash.Alg.setup)
    else if a = ADS.Alg.hash then
      hMP q k secBits (implh.machine CRHash.Alg.hash) (MerkleDamgard.setupTime implh)
    else if a = ADS.Alg.prove then
      pMP q k secBits (implh.machine CRHash.Alg.hash) (MerkleDamgard.setupTime implh)
    else MTV.verifier q (adsPw q secBits) (hPw q k) (implh.machine CRHash.Alg.hash) (MerkleDamgard.setupTime implh)
  deterministic a ha := by
    by_cases h0 : a = ADS.Alg.setup
    · subst h0; exact absurd ha (by decide)
    · simp only [h0, ite_false]
      split_ifs
      · exact deterministic_hMP q k secBits _ (implh.deterministic CRHash.Alg.hash rfl) _
      · exact deterministic_pMP q k secBits _ (implh.deterministic CRHash.Alg.hash rfl) _
      · exact MTV.deterministic_verifier _ _ _ _ (implh.deterministic CRHash.Alg.hash rfl) _

section Machines

variable (implh : Impl CRHash.sig) 

theorem mt_setup : (implementation q k secBits implh).machine ADS.Alg.setup =
    (setMT q k secBits).andThenLin (implh.machine CRHash.Alg.setup) := by simp [implementation]

theorem mt_hash : (implementation q k secBits implh).machine ADS.Alg.hash =
    hMP q k secBits (implh.machine CRHash.Alg.hash) (MerkleDamgard.setupTime implh) := by
  simp [implementation, ADS.Alg.hash, ADS.Alg.setup]

theorem mt_prove : (implementation q k secBits implh).machine ADS.Alg.prove =
    pMP q k secBits (implh.machine CRHash.Alg.hash) (MerkleDamgard.setupTime implh) := by
  simp [implementation, ADS.Alg.hash, ADS.Alg.setup, ADS.Alg.prove]

theorem mt_verify : (implementation q k secBits implh).machine ADS.Alg.verify =
    MTV.verifier q (adsPw q secBits) (hPw q k) (implh.machine CRHash.Alg.hash) (MerkleDamgard.setupTime implh) := by
  simp [implementation, ADS.Alg.hash, ADS.Alg.setup, ADS.Alg.prove, ADS.Alg.verify]

end Machines

/-- **The implementation is a Merkle tree implementation.** -/
theorem isMT_implementation (ht : 0 < q.digestLen) (implh : Impl CRHash.sig) 
    (f : List Bool → List Bool → List Bool) (hc : CompressesBy q k implh f)
    (hwd : CRHash.WellDefined (hParams q k) implh) :
    IsMT q k secBits implh (implementation q k secBits implh) f := by
  refine ⟨hc, ?_, ?_, ?_⟩
  · simp only [ADS.setup, CRHash.setup, out1, Impl.run]
    rw [mt_setup, Machine.run_andThenLin,
      show ADS.paramsWord (adsParams q secBits) = adsPw q secBits from rfl, run_setMT,
      PMF.pure_bind]
    rfl
  · intro Λ hΛ T hT
    have hl := MerkleDamgard.length_le_of_mem_setup _ implh Λ hΛ
    have hF := hF_of q k ht implh f hc hwd Λ hΛ
    have hFl : ∀ z, okL q.itemLen q.digestLen z = true → (f Λ z).length = q.digestLen :=
      fun z hz => length_f_of_wd q k implh f hc hwd Λ hΛ z (by simpa [okL] using hz)
    have hTl : T.length = 2 ^ q.depth := by simpa [adsParams] using hT.1
    have hTx : ∀ x ∈ T, x.length = q.itemLen := fun x hx => by
      simpa [ADS.IsItem, adsParams] using hT.2 x hx
    refine ⟨?_, ?_⟩
    · simp only [ADS.hash, out1, Impl.run]
      rw [mt_hash, ads_outputs_length,
        show encodeTuple (ADS.paramsWord (adsParams q secBits) :: [Λ, encodeTuple T]) =
          encodeTuple [adsPw q secBits, Λ, encodeTuple T] from rfl,
        run_hMP q k secBits _ (f Λ) Λ _ hF hFl hl T hTl hTx, PMF.pure_map, PMF.pure_map,
        decode_one]
      rfl
    · intro i hi1 hi2
      have hx : (T.getD (i - 1) []).length ≤ q.itemLen := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
        exact le_of_eq (hTx _ (List.getElem_mem _))
      simp only [ADS.prove, out1, Impl.run]
      rw [mt_prove, ads_outputs_length,
        show encodeTuple (ADS.paramsWord (adsParams q secBits) ::
            [Λ, unary i, T.getD (i - 1) [], encodeTuple T]) =
          encodeTuple [adsPw q secBits, Λ, unary i, T.getD (i - 1) [], encodeTuple T] from rfl,
        run_pMP q k secBits _ (f Λ) Λ _ hF hFl hl T hTl hTx i hi1 hi2 _ hx, PMF.pure_map,
        PMF.pure_map, decode_one]
      rfl

  · intro Λ hΛ iw x y π
    have hl := MerkleDamgard.length_le_of_mem_setup _ implh Λ hΛ
    have hF := hF_of q k ht implh f hc hwd Λ hΛ
    have hFl : ∀ z, okL q.itemLen q.digestLen z = true → (f Λ z).length = q.digestLen :=
      fun z hz => length_f_of_wd q k implh f hc hwd Λ hΛ z (by simpa [okL] using hz)
    simp only [ADS.verify,out1,Impl.run]
    rw [mt_verify,ads_outputs_length,show ADS.paramsWord (adsParams q secBits)=adsPw q secBits from rfl,
      MTV.run_verifier _ _ _ _ _ _ _ _ _ _ _ hl hF hFl,PMF.pure_map,PMF.pure_map,decode_one,PMF.pure_map]
    cases verifyB q (f Λ) iw x y π <;> rfl

end Foundations.MerkleTree.MTU
