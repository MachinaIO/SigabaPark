import Definitions.Def_Foundations_BonehBoyenPowerTicket

namespace Foundations.BonehBoyen.PowerTicket
open SigabaNeo Cslib Pairing ShamirRoot RSAHashStages RSAHashWires PuncturedPoints

theorem _root_.Foundations.BonehBoyen.blind_root_ticket_commitment (P : CP) (d : ℕ) (a blind : F P) (tags : List (F P)) (cap : tags.length≤d) :
    let cs := (ExceptionalSchedule.coefficients tags).map (blind*·)
    (stage P d tags.length true cs).M.run (SearchWrapper.fields P.val d a.val 0 true).flatten=
      PMF.pure (P.val.g1 (blind*ExceptionalSchedule.value tags a).val) := by sorry
end Foundations.BonehBoyen.PowerTicket
