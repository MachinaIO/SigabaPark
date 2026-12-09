import Definitions.Def_Foundations_ThresholdRSAUnitTape

open Foundations SigabaNeo SigabaNeo.Tape.Prog Foundations.ThresholdRSAUnitTape

theorem solution (w b : ℕ) :
    (AccumulatorSignedPower.machine w b).cost≤AccumulatorSignedPower.bound w b ∧
    ∀ {n : ℕ} [NeZero n], n<2^w → 1<n → ∀ (x y : (ZMod n)ˣ) (z : ℤ), z.natAbs<2^b →
      (AccumulatorSignedPower.machine w b).run (AccumulatorSignedPower.input w b n (y:ZMod n).val
        (x:ZMod n).val z.natAbs (decide (z<0)))=PMF.pure (encodeTuple [word w (y*x^z)]) := by
  exact ⟨AccumulatorSignedPower.cost ..,fun hn h1 x y z hz => signed w b hn h1 x y z hz⟩
