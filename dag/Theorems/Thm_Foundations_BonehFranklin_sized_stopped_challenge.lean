import Definitions.Def_Foundations_BonehFranklinWirePorts

namespace Foundations.BonehFranklin.WirePorts
open SigabaNeo SigabaNeo.Tape.Prog Cslib IndexedSimulator IndexedCacheTape ShamirRoot
open ROM (Word)

theorem _root_.Foundations.BonehFranklin.sized_stopped_challenge (P : CP) (C : Components) (d : Ticket) (idx t : ℕ) (q m : Word) (s : Cache P) :
    challenge P C d idx t q (wire P s) m =
      (BLSBoundedSampler.boundedFin P.val.q t).bind fun v =>
        let u := update P idx q s v
        ChallengePort.out P C d m u.1 u.2 := by sorry
end Foundations.BonehFranklin.WirePorts
