import Definitions.Def_Foundations_OAEPImageValidity

namespace Foundations.OAEPImageValidity
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GGMHM GlueP


theorem _root_.solution {X Y : Type} [DecidableEq Y] (enc : Bool → PMF (Y × ROM.State))
    (I : Y → X) (U : X → ROM.Game Bool)
    (honest : ∀ b c,c∈(enc b).support → (U (I c.1) c.2).map Prod.fst = PMF.pure b)
    (b : Bool) : decision enc (fun c => U (inverse I c)) b = PMF.pure b := by
  exact distinguishing enc I U honest b

end Foundations.OAEPImageValidity
