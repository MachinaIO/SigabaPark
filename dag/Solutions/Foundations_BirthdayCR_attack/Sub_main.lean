import Definitions.Def_Foundations_BirthdayCR

open SigabaNeo Foundations Foundations.BirthdayCR

theorem solution (p : CRHash.Params) (I : Impl CRHash.sig) (n : ℕ)
    (hn : n ∈ p.msgLens) (hw : CRHash.WellDefined p I) (hm : 100*2^p.digestLen ≤ 2^n) :
    let B := inputBound p (I.machine CRHash.Alg.setup).time
    let k := DistinctDigest.samples (2^p.digestLen)
    let T := BirthdayCost.total B k n p.digestLen (I.machine CRHash.Alg.hash).cost
    let A := adversary p I n
    A.cost ≤ T ∧ (1/2 : ℝ) ≤ prob (CRHash.crExp p I A) (· = true) ∧
      ((T : ℝ) < (2 : ℝ)^p.secBits / 2 → ¬ CRHash.CollisionResistant p I) := by
  dsimp only
  have hc := BirthdayCost.cost I (inputBound p (I.machine CRHash.Alg.setup).time)
    (DistinctDigest.samples (2^p.digestLen)) n p.digestLen
  have hs := success p I n hn hw hm
  refine ⟨hc,hs,?_⟩
  intro h hcr
  have e := hcr (adversary p I n)
  unfold WinBits at e
  have c : ((adversary p I n).cost : ℝ) ≤ _ := Nat.cast_le.mpr hc
  have hp := mul_le_mul_of_nonneg_left hs (by positivity : (0:ℝ) ≤ 2^p.secBits)
  linarith
