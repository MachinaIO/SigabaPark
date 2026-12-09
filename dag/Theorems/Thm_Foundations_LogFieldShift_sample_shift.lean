import Definitions.Def_Foundations_LogFieldShift

open SigabaNeo Foundations Foundations.LogFieldShift SigabaNeo.Lattices.Algo

theorem Foundations.LogFieldShift.sample_shift (P : ZP) [NeZero P.q] (h : P.Valid) (T : ℕ) (a : ZMod P.q) :
    (draw P T).M.cost ≤ (draw P T).bound ∧
    (draw P T).M.run (encodeTuple [encoding P a]) = (uniformWord T).map
      (fun s => encodeTuple [encoding P (a+(val s : ℕ)),s]) := by
  sorry
