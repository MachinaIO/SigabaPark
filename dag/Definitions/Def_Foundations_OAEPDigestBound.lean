import Definitions.Def_Foundations_OAEPFreshChallenge
/-! # Validation when the OAEP data mask has not been exposed
Every byte-canonical decryption with a fresh mask must first match
the public h-bit digest. This is an inverse-digest-space upper bound
for any value of the other masked block, including a malformed one. -/
namespace Foundations.OAEPDigestBound
open SigabaNeo Cslib ROM OAEPMaskingROM
open scoped ENNReal

theorem prefix_of_read (z : ℕ) (digest raw : Word) (ok : (OAEPData.read z digest raw).isSome) :
    raw.take digest.length=digest := by
  obtain ⟨m,hm⟩ := Option.isSome_iff_exists.mp ok
  obtain ⟨_,rfl⟩ := (OAEPData.parse_iff _ _ _ _).mp hm
  simp [OAEPData.block,List.append_assoc]

theorem uniform_accept (z : ℕ) (digest : Word) (fits : digest.length≤z) :
    (uniformWord z).toOuterMeasure {raw | (OAEPData.read z digest raw).isSome}≤
      ((2:ℝ≥0∞)^digest.length)⁻¹ := by
  have proj : (uniformWord z).map (List.take digest.length)=uniformWord digest.length :=
    BitString.uniformList_take fits
  calc _ ≤ (uniformWord z).toOuterMeasure ((List.take digest.length) ⁻¹' {digest}) := by
             apply PMF.toOuterMeasure_mono
             intro raw hr;exact prefix_of_read z digest raw hr.1
       _ = _ := (PMF.toOuterMeasure_map_apply _ _ _).symm
       _ ≤ _ := by
             rw [proj,PMF.toOuterMeasure_apply_singleton]
             simpa using BitString.uniformList_apply_le digest.length digest

theorem masked (z : ℕ) (digest v : Word) (hv : v.length=z) (fits : digest.length≤z) :
    (uniformWord z).toOuterMeasure {mask | (OAEPData.read z digest (OTP.xorWord v mask)).isSome}≤
      ((2:ℝ≥0∞)^digest.length)⁻¹ := by
  have h := uniform_accept z digest fits
  rw [←OAEPFreshChallenge.shift z v hv,PMF.toOuterMeasure_map_apply] at h
  exact h

theorem fresh_call (f : OAEPGuardedGame.Format) (seed v : Word) (s : ROM.State)
    (hs : seed.length=f.h) (hv : v.length=f.z)
    (miss : s.table.lookup (code false seed)=none) :
    (call (params f.h f.z) false f.z seed s).toOuterMeasure
      {a | (OAEPData.read f.z f.digest (OTP.xorWord v a.1)).isSome} ≤ ((2:ℝ≥0∞)^f.h)⁻¹ := by
  have cap : (code false seed).length≤(params f.h f.z).maxInput := by simp [params,code,hs]
  have h := masked f.z f.digest v hv (by rw [f.digestWidth];have := f.capacity;omega)
  rw [←fresh _ false seed _ s cap miss (le_max_right ..),PMF.toOuterMeasure_map_apply,f.digestWidth] at h
  exact h
end Foundations.OAEPDigestBound
