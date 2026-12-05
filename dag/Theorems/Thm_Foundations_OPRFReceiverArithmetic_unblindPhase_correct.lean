import Definitions.Def_Foundations_OPRFReceiverGroupLaw

open Foundations Foundations.OPRFReceiverArithmetic
open SigabaNeo OPRFRegisterPower
variable {p q : ℕ} [Fact q.Prime] [NeZero p]

theorem Foundations.OPRFReceiverArithmetic.unblindPhase_correct (w : ℕ) (hp : 1<p) (room : 2*p≤2^w) (qp : q≤p)
    (z u : (ZMod p)ˣ) (hu : u^q=1) (r : (ZMod q)ˣ) (t : ZMod q) :
    (unblind w p q).M.run (packet w (residue z) (residue u) (r : ZMod q).val t.val) =
      PMF.pure (num w (residue ((z / u^t.val)^((r⁻¹ : (ZMod q)ˣ) : ZMod q).val))) := by
  sorry
