import Definitions.Def_Foundations_IDHostRandom

open SigabaNeo Cslib Turing.MultiTapeTM Foundations Foundations.IDHostRandom Foundations.IDHostCircuit
open Foundations.IDNamedFork (C)

/-- A randomized closed scheduler invoking the extractor on the common public input. -/
theorem solution (i : Arg) (x p y : W) (cap : (encodeTuple [x,p,y]).length ≤ i.L) :
    (machine i).run (encodeTuple [x,p,y])=(uniformWord i.A.time).bind fun b =>
      (Probability.PMF.uniformOfFintype (Fin i.r → C i.h)).bind fun v =>
      (Probability.PMF.uniformOfFintype (Fin i.r → C i.h)).bind fun u => i.E.run (payload i x b p y v u) := by
  exact IDHostRandom.execution i x p y cap
