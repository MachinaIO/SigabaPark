import Definitions.Def_WE_PraxisPQ

open AdvancedEncryption.WE.PraxisPQ

/-- Concrete union-bound soundness budget for Praxis-style bounded decryption search:
with at most `T ≤ 2^36` decryption trials and per-trial false-accept probability
`0 ≤ pfa ≤ 2^{-168}`, total soundness error `unionSoundness T pfa` is at most
`2^{-132}` (preserving `< 2^{-128}` soundness with 4 bits of margin). -/
theorem AdvancedEncryption.WE.PraxisPQ.bounded_search_soundness_budget
    (T : ℕ) (pfa : ℚ)
    (hpfa0 : 0 ≤ pfa)
    (hT : (T : ℚ) ≤ (2 ^ 36 : ℚ))
    (hpfa : pfa ≤ (1 / (2 ^ 168 : ℚ))) :
    unionSoundness T pfa ≤ (1 / (2 ^ 132 : ℚ)) := by
  sorry
