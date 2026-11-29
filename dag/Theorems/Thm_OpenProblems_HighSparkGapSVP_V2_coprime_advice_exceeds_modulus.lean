import Definitions.Def_Open_HighSparkGapSVP_V2

open OpenProblems.HighSparkGapSVP_V2

theorem OpenProblems.HighSparkGapSVP_V2.coprime_advice_exceeds_modulus (n c q A : ℕ) (hn : 4 ≤ n) (hc : n ≤ c)
    (hq : q ≤ 2 ^ (8*(n+c+1))) (hA : 0 < A)
    (f : ThreeCNF n c → ℕ)
    (hmin : ∀ φ, isSatCNF φ → 2 ≤ f φ)
    (hdiv : ∀ φ, isSatCNF φ → f φ ∣ A)
    (hcop : ∀ φ ψ, φ ≠ ψ → isSatCNF φ → isSatCNF ψ → (f φ).Coprime (f ψ)) :
    q < A := by sorry
