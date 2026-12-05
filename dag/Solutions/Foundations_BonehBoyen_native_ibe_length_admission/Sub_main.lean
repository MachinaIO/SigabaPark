import Definitions.Def_Foundations_BonehBoyenDomainPorts

namespace Foundations.BonehBoyen.DomainPorts
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib LamportTapeHandler GGMHM GlueP
open BLSRecognition

theorem _root_.solution (p : IBE.Params) (key : Bool) (N : ℕ) (S : ShamirRoot.Stage) (q no yes : List Bool)
    (fit : (encodeTuple [q,no,yes]).length≤N) :
    (BLSAdmission.stage (recognizer (if key then p.idLens else p.msgLens)) N S).M.run (encodeTuple [q,no,yes])=
      if (if key then IBE.IsId p q else IBE.IsMsg p q) then S.M.run yes else PMF.pure no :=
  Foundations.BonehBoyen.DomainPorts.admit p key N S q no yes fit
end Foundations.BonehBoyen.DomainPorts
