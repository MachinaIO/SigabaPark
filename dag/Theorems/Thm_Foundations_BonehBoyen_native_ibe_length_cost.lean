import Definitions.Def_Foundations_BonehBoyenDomainPorts

namespace Foundations.BonehBoyen.DomainPorts
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib LamportTapeHandler GGMHM GlueP
open BLSRecognition

theorem _root_.Foundations.BonehBoyen.native_ibe_length_cost (lens : Finset ℕ) :
    (test lens).cost≤(KM+6*3^42*65*241)*(4*(list lens).sum+8*(list lens).length+3)^2 := by sorry
end Foundations.BonehBoyen.DomainPorts
