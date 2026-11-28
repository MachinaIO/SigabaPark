import Definitions.Def_WE_MinRankLWE

open AdvancedEncryption.WE.MinRankLWE

theorem AdvancedEncryption.WE.MinRankLWE.honest_cancellation
    {q k n d1 d2 L : ℕ}
    (A : Matrix (Fin k) (Fin n) (ZMod q))
    (M : Fin L → Matrix (Fin d1) (Fin d2) (ZMod q))
    (S : Matrix (Fin d1) (Fin k) (ZMod q))
    (r : Fin d2 → ZMod q)
    (E_X : Matrix (Fin d1) (Fin n) ℤ)
    (E_Y : Matrix (Fin L) (Fin n) ℤ)
    (a : Fin L → ZMod q)
    (u : Fin d1 → ZMod q)
    (v : Fin d2 → ZMod q)
    (c : ZMod q)
    (hw : IsRankOneWitness M a u v)
    (hc : c = ∑ b : Fin d2, v b * r b)
    (l : Fin n) :
    linearTest a (fun i => c * u i) (encX A S E_X) (encY A M S r E_Y) l =
      (∑ j : Fin L, a j * (E_Y j l : ZMod q)) -
        c * (∑ i : Fin d1, u i * (E_X i l : ZMod q)) := by sorry
