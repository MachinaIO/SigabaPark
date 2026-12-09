import Definitions.Def_Foundations_LinearSigma_Exact
import Definitions.Def_Foundations_Impl_Okamoto_Linear

open SigabaNeo Cslib Foundations Foundations.LinearSigma

theorem Foundations.LinearSigma.perfect_simulation_obstruction {V Y : Type} [AddCommGroup V] [Module (ZMod 3) V]
    (M : Model 3 (ZMod 3) V Y) (p : SigmaProtocol.Params) (I : Impl SigmaProtocol.sig)
    (μ : PMF (ZMod 3)) (laws : Laws M p μ I) (y : Y) (allW : ∀ x, M.rel.rel x y)
    (c : List Bool) (hc : SigmaProtocol.IsChal p c) (h1 : challenge 3 c = 1) :
    ¬ SigmaProtocol.SpecialHVZK M.rel p I := by sorry
