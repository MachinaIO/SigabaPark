import Definitions.Def_Foundations_BonehBoyenSigningSetup

namespace Foundations.BonehBoyen.SigningSetup
open SigabaNeo Cslib Pairing PuncturedPoints RSAHashStages RSAHashWires ShamirRoot

theorem _root_.solution (P : CP) (d : ℕ) (a blind u : F P) (tags : List (F P)) (hu : u∈tags)
    (enough : tags.length≤d) (good : -a∉tags) :
    let cs := (ExceptionalSchedule.coefficients (tags.erase u)).map (blind*·)
    (PowerTicket.stage P d (tags.erase u).length true cs).M.run (SearchWrapper.fields P.val d a.val 0 true).flatten=
      PMF.pure (P.val.g1 ((blind*ExceptionalSchedule.value tags a)/(a+u)).val) :=
  Foundations.BonehBoyen.SigningSetup.slot P d a blind u tags hu enough good
end Foundations.BonehBoyen.SigningSetup
