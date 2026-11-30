import Definitions.Def_Foundations_FiniteDist

open Foundations SigabaNeo Cslib.Probability.PMF FiniteDist

theorem Foundations.FiniteDist.modulo_bias (N q : ℕ) [NeZero N] [NeZero q] (p : PMF (Fin N))
    (encode : ZMod q → List Bool) (A : Machine) :
    let U := Cslib.Probability.PMF.uniformOfFintype (Fin N)
    let V := Cslib.Probability.PMF.uniformOfFintype (ZMod q)
    let reduce := fun x : Fin N => (x.val : ZMod q)
    dist (U.map reduce) V ≤ (N % q : ℕ) / (N:ℝ) ∧
    |A.acceptProb ((p.map reduce).map encode) - A.acceptProb (V.map encode)| ≤
      |A.acceptProb (p.map (encode ∘ reduce)) - A.acceptProb (U.map (encode ∘ reduce))| +
        (N % q : ℕ) / (N:ℝ) := by
  sorry
