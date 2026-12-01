import Definitions.Def_Foundations_ThresholdBLSRuntimeGroups

open Foundations Foundations.ThresholdBLSRuntimeGroups
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing Cslib GlueP NumberKit GGMHM

theorem solution (w owners rows : ℕ) (xs : List (List Word)) (pad : Word)
    (width : ∀ ys∈xs,∀ x∈ys,(MultiTapeTM.frame x).length=w)
    (ownerCap : xs.length≤owners) (rowCap : (xs.map List.length).sum≤rows)
    (paddedCap : ((xs.map encodeTuple).flatten++pad).length≤rows*w) :
    (machine w owners rows).run (encodeTuple [schedule (xs.map List.length),(xs.map encodeTuple).flatten++pad])=
      PMF.pure (encodeTuple (xs.map encodeTuple)) := by
  exact Foundations.ThresholdBLSRuntimeGroups.grouped w owners rows xs pad width ownerCap rowCap paddedCap
