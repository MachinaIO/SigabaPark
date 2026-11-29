import Definitions.Def_WE_PraxisPQ

open AdvancedEncryption.WE.PraxisPQ

theorem solution
    (T : ℕ) (pfa : ℚ)
    (hpfa0 : 0 ≤ pfa)
    (hT : (T : ℚ) ≤ (2 ^ 36 : ℚ))
    (hpfa : pfa ≤ (1 / (2 ^ 168 : ℚ))) :
    unionSoundness T pfa ≤ (1 / (2 ^ 132 : ℚ)) := by
  unfold unionSoundness
  calc
    (T : ℚ) * pfa ≤ (2 ^ 36 : ℚ) * (1 / (2 ^ 168 : ℚ)) :=
      mul_le_mul hT hpfa hpfa0 (by norm_num)
    _ = (1 / (2 ^ 132 : ℚ)) := by norm_num
