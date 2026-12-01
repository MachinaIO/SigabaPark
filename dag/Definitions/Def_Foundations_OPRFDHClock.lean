import Definitions.Def_Foundations_OPRFDHSenderView
import Definitions.Def_Foundations_SigmaCoinDenominator

/-! # Exact OPRF2 blinding and a finite fair-coin clock
Even with the first hash reply fixed, the receiver's first group message in OPRF2
is exactly uniform. A closed clocked blinder fed this reply as input cannot
realize that law in odd prime order. A bounded implementation needs a sampling
error term or an external source of exact field samples. -/
namespace Foundations.OPRFDHClock
open SigabaNeo Cslib.Probability.PMF OPRFDHSenderView

theorem message (q : ℕ) [Fact q.Prime] (a k : ZMod q) :
    (run a k (fun v => PMF.pure (v,0))).map Prod.fst = uniformOfFintype (ZMod q) := by
  rw [sender_view]
  simp

theorem clock (q : ℕ) [hp : Fact q.Prime] (odd : 2<q) (a k : ZMod q)
    (M : Machine) (input : List Bool) (decode : List Bool → ZMod q) :
    (M.run input).map decode ≠ (run a k (fun v => PMF.pure (v,0))).map Prod.fst := by
  rw [message]
  intro h
  have hd := SigmaCoinDenominator.divisor M input decode h
  rw [ZMod.card] at hd
  have small := Nat.le_of_dvd (by decide : 0<2) (hp.out.dvd_of_dvd_pow hd)
  omega

end Foundations.OPRFDHClock
