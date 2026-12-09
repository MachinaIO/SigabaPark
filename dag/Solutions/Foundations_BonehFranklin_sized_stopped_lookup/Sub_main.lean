import Definitions.Def_Foundations_BonehFranklinWirePorts

namespace Foundations.BonehFranklin.WirePorts
open SigabaNeo SigabaNeo.Tape.Prog Cslib IndexedSimulator IndexedCacheTape ShamirRoot
open ROM (Word)

theorem _root_.solution (P : CP) (a β ρ z : Fin P.val.q) (idx t : ℕ) (pub : Bool) (q : Word) (s : Cache P) :
    let d := ticket P a β ρ z
    lookup P d idx t pub q (wire P s) =
      (BLSBoundedSampler.boundedFin P.val.q t).map fun v =>
        let u := update P idx q s v
        rendered P d pub u.1 u.2 :=
  Foundations.BonehFranklin.WirePorts.lookup_run P a β ρ z idx t pub q s
end Foundations.BonehFranklin.WirePorts
