import Definitions.Def_WE_PraxisPQ

open AdvancedEncryption.WE.PraxisPQ

/-- Exact degree-2 noisy product expansion over `ZMod q`:
`(u + eL) * (v + eR) = u * v + (u * eR + eL * v + eL * eR)`, and whenever `u * v = 0`,
the noisy product equals `deg2NoiseTerm u v eL eR`. -/
theorem AdvancedEncryption.WE.PraxisPQ.deg2_noisy_product_expansion
    (q : ℕ) (u v eL eR : ZMod q) :
    noisyDeg2Eval u v eL eR = u * v + deg2NoiseTerm u v eL eR ∧
    (u * v = 0 → noisyDeg2Eval u v eL eR = deg2NoiseTerm u v eL eR) := by
  sorry
