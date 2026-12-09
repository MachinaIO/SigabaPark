import Definitions.Def_Foundations_OPRFReceiverGroupLaw

open Foundations Foundations.OPRFReceiverArithmetic
open SigabaNeo OPRFRegisterPower
variable {p q : ℕ} [Fact q.Prime] [NeZero p]

theorem solution (w : ℕ) (hp : 1<p) (room : 2*p≤2^w) (qp : q≤p)
    (a g : (ZMod p)ˣ) (r : (ZMod q)ˣ) (t : ZMod q) :
    (blind w p).M.run (packet w (residue a) (residue g) (r : ZMod q).val t.val) =
      PMF.pure (num w (residue (a^(r : ZMod q).val * g^t.val))) := by
  exact Foundations.OPRFReceiverArithmetic.blind_group w hp room qp a g r t
