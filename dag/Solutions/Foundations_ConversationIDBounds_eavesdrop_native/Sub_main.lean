import Definitions.Def_Foundations_ConversationIDBounds

namespace Foundations.ConversationIDBounds
open SigabaNeo Cslib Crypto.Protocols.SigmaProtocol Probability SigmaCompose SigmaIdentification
open ConversationNativeBound
open Cslib.Probability.PMF
variable {C X Y T Z S : Type} [Fintype C] [Nonempty C]
variable [Fintype X] [Fintype Y] [Fintype T] [Fintype Z]
variable (P : Protocol C X Y T Z) (keys : PMF (X × Y)) (Q : ℕ)


theorem _root_.solution (A : Impersonator (Y × RepeatedID.Views C T Z Q) T C Z)
    {finish : X × Y → List (T × C × Z) → PMF Bool} (M : Components Q finish)
    (q t N L : ℕ) (δ : ℝ) (terminal : ∀ k vs,dist (finish k vs)
      (ComputationalViews.fromList Q (ComputationalViews.directTest P Q A k) vs) ≤ ε q t L) (hr : ∀ k,dist (M.real k) (real P k) ≤ ε q t N)
    (hs : ∀ k,dist (M.sim k) (sim P k) ≤ ε q t N)
    (adv : ∀ i,|(game M keys (real P) i true).toReal-(game M keys (sim P) i true).toReal| ≤ δ) :
    ((asSigma P).eavesdropAttack keys Q A true).toReal ≤
      ((asSigma P).directAttack keys (A.withSimulatedViews P.sim) true).toReal + Q*loss Q q t N L δ := by
  exact eavesdrop P keys Q A M q t N L δ terminal hr hs adv

end Foundations.ConversationIDBounds
