import Definitions.Def_WE_MinRankLWE

open AdvancedEncryption.WE.MinRankLWE

theorem AdvancedEncryption.WE.MinRankLWE.linear_test_soundness
    {q k d1 d2 L : ℕ}
    (M : Fin L → Matrix (Fin d1) (Fin d2) (ZMod q))
    (S : Matrix (Fin d1) (Fin k) (ZMod q))
    (r : Fin d2 → ZMod q)
    (a : Fin L → ZMod q)
    (w : Fin d1 → ZMod q)
    (hS : LinearIndependent (ZMod q) S)
    (hzero : ∀ t : Fin k, signalLinComb M S r a w t = 0) :
    ∀ i : Fin d1, ∑ j : Fin L, a j * (∑ b : Fin d2, M j i b * r b) = w i := by sorry
