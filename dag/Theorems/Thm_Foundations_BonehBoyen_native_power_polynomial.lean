import Definitions.Def_Foundations_BonehBoyenPowerTicket

namespace Foundations.BonehBoyen.PowerTicket
open SigabaNeo Cslib Pairing ShamirRoot RSAHashStages RSAHashWires PuncturedPoints

theorem _root_.Foundations.BonehBoyen.native_power_polynomial (P : CP) (d n : ℕ) (strong : Bool) (a : F P) (aux : ℕ) (cs : List (F P))
    (enough : n≤d) (len : cs.length=n+1) :
    (stage P d n strong cs).M.run (SearchWrapper.fields P.val d a.val aux strong).flatten=
      PMF.pure (P.val.g1 (evalPoly a cs).val) := by sorry
end Foundations.BonehBoyen.PowerTicket
