import Definitions.Def_Foundations_BirthdayCR

open SigabaNeo Foundations Foundations.BirthdayCR

theorem Foundations.BirthdayCR.attack (p : CRHash.Params) (I : Impl CRHash.sig) (n : ℕ)
    (hn : n ∈ p.msgLens) (hw : CRHash.WellDefined p I) (hm : 100*2^p.digestLen ≤ 2^n) :
    let B := inputBound p (I.machine CRHash.Alg.setup).time
    let k := DistinctDigest.samples (2^p.digestLen)
    let T := BirthdayCost.total B k n p.digestLen (I.machine CRHash.Alg.hash).cost
    let A := adversary p I n
    A.cost ≤ T ∧ (1/2 : ℝ) ≤ prob (CRHash.crExp p I A) (· = true) ∧
      ((T : ℝ) < (2 : ℝ)^p.secBits / 2 → ¬ CRHash.CollisionResistant p I) := by
  sorry
