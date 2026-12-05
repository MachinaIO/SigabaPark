import Definitions.Def_Foundations_SubsetSumMask

open Foundations Cslib Cslib.Probability.PMF SubsetSumMask

theorem Foundations.SubsetSumGenerator.coordinate_planted {n q : ℕ} [NeZero q] (s : Fin n → Bool) (i : Fin n) :
    (uniformOfFintype ((Fin n → ZMod q) × ZMod q)).map
      (fun v => transform i (s i) v.1 (BitString.SubsetSum.hash v.1 s) v.2) =
      (uniformOfFintype (Fin n → ZMod q)).map (fun a => (a,BitString.SubsetSum.hash a s)) := by
  sorry
