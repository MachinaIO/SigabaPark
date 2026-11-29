import Definitions.Def_WE_PraxisPQ

open AdvancedEncryption.WE.PraxisPQ

theorem solution
    (q : ℕ) (u v eL eR : ZMod q) :
    noisyDeg2Eval u v eL eR = u * v + deg2NoiseTerm u v eL eR ∧
    (u * v = 0 → noisyDeg2Eval u v eL eR = deg2NoiseTerm u v eL eR) := by
  constructor
  · simp only [noisyDeg2Eval, deg2NoiseTerm]
    ring
  · intro huv
    simp only [noisyDeg2Eval, deg2NoiseTerm]
    calc
      (u + eL) * (v + eR) = u * v + (u * eR + eL * v + eL * eR) := by ring
      _ = 0 + (u * eR + eL * v + eL * eR) := by rw [huv]
      _ = u * eR + eL * v + eL * eR := by ring
