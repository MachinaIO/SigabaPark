import Definitions.Def_Foundations_FSForgeExtraction

/-! # Key averaging and bit loss of Fiat–Shamir forking in the ROM
The square root may be taken after averaging the inverter's success over key
generation. Guessing a verifier session costs r bits for at most 2^r sessions.
The square-root term halves the remaining extraction bits. -/
namespace Foundations.FSForkBits
open SigabaNeo Cslib Probability ROM FSForgeExtraction
open scoped ENNReal Real

theorem average {α : Type} (K : PMF α) (f : α → ℝ≥0∞) (valid : ∀ a, f a ≤ 1)
    (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (∑' a, K a * ENNReal.ofReal (u+√(v*(f a).toReal))) ≤
      ENNReal.ofReal (u+√(v*(∑' a, K a*f a).toReal)) := by
  let g := fun a => √((f a).toReal)
  have f1 (a : α) : (f a).toReal ≤ 1 := by simpa using ENNReal.toReal_mono (by simp) (valid a)
  have g0 (a : α) : 0 ≤ g a := Real.sqrt_nonneg _
  have g1 (a : α) : g a ≤ 1 := Real.sqrt_le_one.mpr (f1 a)
  have finite (a : α) : f a ≠ ⊤ := ne_top_of_le_ne_top (by simp) (valid a)
  have L : (∑' a, K a * ENNReal.ofReal (u+√(v*(f a).toReal))) ≤ ENNReal.ofReal (u+√v) := by
    calc _ ≤ ∑' a, K a * ENNReal.ofReal (u+√v) := by
           apply ENNReal.tsum_le_tsum
           intro a
           gcongr
           exact mul_le_of_le_one_right hv (f1 a)
         _ = _ := by rw [ENNReal.tsum_mul_right,K.tsum_coe,one_mul]
  apply (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top L) ENNReal.ofReal_ne_top).mp
  rw [ENNReal.tsum_toReal_eq (fun a => ENNReal.mul_ne_top (K.apply_ne_top a) ENNReal.ofReal_ne_top),
    ENNReal.toReal_ofReal (by positivity),ENNReal.tsum_toReal_eq (fun a => ENNReal.mul_ne_top (K.apply_ne_top a) (finite a))]
  simp only [ENNReal.toReal_mul,Real.sqrt_mul hv]
  have hj := Probability.PMF.sq_tsum_le_tsum_sq K g0 g1
  simp only [g,Real.sq_sqrt ENNReal.toReal_nonneg] at hj
  have hs := Probability.PMF.summable_toReal K
  have hsg : Summable fun a => (K a).toReal * g a := hs.of_nonneg_of_le
    (fun a => mul_nonneg ENNReal.toReal_nonneg (g0 a)) fun a => mul_le_of_le_one_right ENNReal.toReal_nonneg (g1 a)
  calc _ = ∑' a, ((K a).toReal*u + √v*((K a).toReal*g a)) := by
          apply tsum_congr
          intro a
          rw [ENNReal.toReal_ofReal (by positivity)]
          dsimp [g]
          ring
       _ = u + √v*(∑' a, (K a).toReal*g a) := by
          rw [(hs.mul_right u).tsum_add (hsg.mul_left (√v)),tsum_mul_right,tsum_mul_left,
            Probability.PMF.tsum_toReal,one_mul]
       _ ≤ _ := by
          apply add_le_add le_rfl
          apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
          exact (le_abs_self _).trans (Real.abs_le_sqrt hj)

/-- If the query budget is 2^r, then challenge length b+r+2 and average extraction
security 2b+r+4 suffice for b forgery bits when programming costs at most 2^(-b-2). -/
theorem bits (b r ℓ q : ℕ) (queries : q ≤ 2^r) (length : b+r+2 ≤ ℓ)
    (p inv loss : ℝ) (hinv : inv ≤ 1/(2:ℝ)^(2*b+r+4))
    (hloss : loss ≤ 1/(2:ℝ)^(b+2))
    (bound : p ≤ q/(2:ℝ)^ℓ + √(q*inv)+loss) : p ≤ 1/(2:ℝ)^b := by
  have hq : (q : ℝ) ≤ 2^r := by exact_mod_cast queries
  have hd : (2:ℝ)^(b+r+2) ≤ 2^ℓ := by gcongr; norm_num
  have term : (q:ℝ)/2^ℓ ≤ 1/2^(b+2) := by
    apply le_trans (div_le_div₀ (by positivity) hq (by positivity) hd)
    rw [show b+r+2=(b+2)+r by omega,pow_add]
    apply le_of_eq
    field_simp
  have sq : (q:ℝ)*inv ≤ (1/2^(b+2):ℝ)^2 := by
    calc _ ≤ (q:ℝ)*(1/2^(2*b+r+4):ℝ) := by gcongr
         _ ≤ (2:ℝ)^r*(1/2^(2*b+r+4)) := by gcongr
         _ = _ := by rw [show 2*b+r+4 = (b+2)*2+r by omega,pow_add,pow_mul]; field_simp
  have rt := Real.sqrt_le_iff.mpr ⟨by positivity,sq⟩
  calc p ≤ _ := bound
       _ ≤ 1/2^(b+2)+1/2^(b+2)+1/2^(b+2) := by linarith
       _ ≤ _ := by rw [pow_add]; field_simp; norm_num

open SigmaProtocol FiatShamirROMProgramming FiatShamirROMSigning FSForgeExtraction

/-- Per-adversary stable ROM forgery bound, averaged over the generated keys. All exponents
and losses are explicit. The extractor's success is averaged before measuring its bits. -/
theorem stable {R : Relation} (ps : Signature.Params) (p : SigmaProtocol.Params)
    (I : SigabaNeo.Impl SigmaProtocol.sig) (cap : ℕ) (J : ROMSignature.Implementation) (K : PMF (R.X × R.Y))
    (sk : R.X × R.Y → Word) (kg : KeyLaw ⟨cap,p.chalLen⟩ ps J K sk)
    (sign : SignLaw p I ⟨cap,p.chalLen⟩ ps J K sk) (valid : ∀ xy ∈ K.support, R.rel xy.1 xy.2)
    (δ η : ℝ≥0∞) (unpred : Unpredictable (R := R) p I δ)
    (approx : ∀ xy ∈ K.support, ∀ c, IsChal p c →
      CloseTo (honestGiven p I xy.1 xy.2 c) (simulate p I xy.2 c) η)
    (fits : ∀ xy ∈ K.support, ∀ m, Signature.IsMsg ps m → ∀ ts ∈ (commit p I xy.1 xy.2).support,
      (coordinate m ts.1).length ≤ cap)
    (ver : ∀ xy ∈ K.support, VerifyLaw ps p I xy.2 cap J) (ss : SpecialSound R p I)
    (A : Machine 2) (Q k : ℕ)
    (total : ∀ xy ∈ K.support, (A.machine.runOracle A.time (FSClockedReplay.input ps xy.2)).IsQueryBounded Q)
    (signs : ∀ xy ∈ K.support, OracleComp.IsCostBounded (Sum.elim (fun _ => 0) proofCost)
      (A.machine.runOracle A.time (FSClockedReplay.input ps xy.2)) k)
    (b r : ℕ) (queries : A.time+1 ≤ 2^r) (length : b+r+2 ≤ p.chalLen)
    (inversion : (∑' xy, K xy * extracted ps p I xy.2 cap A).toReal ≤ 1/(2:ℝ)^(2*b+r+4))
    (loss : k*(Q*δ+η) ≤ ENNReal.ofReal (1/(2:ℝ)^(b+2))) :
    prob (ROMSignature.forgeExp ⟨cap,p.chalLen⟩ ps J none A) (Signature.Wins ps) ≤ 1/(2:ℝ)^b := by
  let f := fun xy : R.X × R.Y => extracted ps p I xy.2 cap A
  have f1 (xy) : f xy ≤ 1 := Probability.PMF.toOuterMeasure_le_one _ _
  have first := FSForgeExtraction.stable ps p I cap J K sk kg sign valid δ η unpred approx fits ver ss A Q k total signs
  have avg := average K f f1 ((A.time+1:ℕ)/(2:ℝ)^p.chalLen) (A.time+1:ℕ) (by positivity) (by positivity)
  have h := first.trans (add_le_add avg loss)
  have real := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,ENNReal.ofReal_ne_top⟩) h
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity)] at real
  exact bits b r p.chalLen (A.time+1) queries length _ _ _ inversion le_rfl real

end Foundations.FSForkBits
