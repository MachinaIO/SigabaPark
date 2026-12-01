import Definitions.Def_Foundations_OPRFReceiverSession

open Foundations Foundations.OPRFReceiverArithmetic
open SigabaNeo Cslib OPRFRegisterPower OPRFDHNonceTape
variable {p q : ℕ} [Fact q.Prime] [NeZero p] {X Y S : Type}

theorem Foundations.OPRFReceiverArithmetic.statefulReceiver_law (w b t : ℕ) (hp : 1<p) (room : 2*p≤2^w) (qp : q≤p)
    (g u : (ZMod p)ˣ) (hu : u^q=1) (x : X) (hash₁ : X → StateT S PMF (ZMod p)ˣ)
    (sender : (ZMod p)ˣ → StateT S PMF (ZMod p)ˣ) (hash₂ : X × (ZMod p)ˣ → StateT S PMF Y) (s : S) :
    session (q:=q) w b t g u x hash₁ sender hash₂ s = protocol (q:=q) w b t g u x hash₁ sender hash₂ s := by
  sorry
