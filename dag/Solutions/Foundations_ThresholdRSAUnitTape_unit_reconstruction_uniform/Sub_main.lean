import Definitions.Def_Foundations_ThresholdRSAUnitTape

open SigabaNeo SigabaNeo.Tape.Prog Foundations Foundations.ThresholdRSAUnitTape

theorem solution (w n : ℕ) [NeZero n] (i j : Fin 3) (hij : i≠j) :
    (combine w n i j).cost≤budget w ∧
    (n<2^w → 1<n → ∀ (d u v : ℤ) (c : (ZMod n)ˣ),
      (combine w n i j).run (input w (ThresholdRSAThree.response c (ThresholdRSAThree.keys d u v i))
        (ThresholdRSAThree.response c (ThresholdRSAThree.keys d u v j)))=PMF.pure (encodeTuple [word w (c^d)])) := by
  refine ⟨cost ..,fun hn h1 d u v c => ?_⟩
  rw [combine_law hn h1,ThresholdRSAThree.recover d u v c i j hij]
