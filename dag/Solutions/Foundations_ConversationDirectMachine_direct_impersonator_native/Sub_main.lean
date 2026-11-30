import Definitions.Def_Foundations_ConversationDirectMachine

namespace Foundations.ConversationDirectMachine
open SigabaNeo Cslib Crypto.Protocols.SigmaProtocol Probability Probability.PMF
open SigmaCompose SigmaIdentification ConversationNativeBound ConversationIDBounds ConversationBatch
variable {C X Y T Z : Type} [Fintype C] [Nonempty C] [Fintype X] [Fintype Y] [Fintype T] [Fintype Z]
variable {Q : ℕ} (P : Protocol C X Y T Z) (A : Impersonator (Y × RepeatedID.Views C T Z Q) T C Z)

variable {A} (B : Ports A)

theorem _root_.solution (keys : PMF (X × Y))
    {finish : X × Y → List (T × C × Z) → PMF Bool} (M : Components Q finish)
    (q t N L : ℕ) (δ : ℝ) (terminal : ∀ k vs,dist (finish k vs)
      (ComputationalViews.fromList Q (ComputationalViews.directTest P Q A k) vs) ≤ ε q t L)
    (hr : ∀ k,dist (M.real k) (real P k) ≤ ε q t N) (hs : ∀ k,dist (M.sim k) (sim P k) ≤ ε q t N)
    (hp : ∀ y,dist (B.law y) (simulateConversation P.sim y) ≤ ε q t N)
    (adv : ∀ i,|(game M keys (real P) i true).toReal-(game M keys (sim P) i true).toReal| ≤ δ) :
    ((asSigma P).eavesdropAttack keys Q A true).toReal ≤
      ((asSigma P).directAttack keys (adversary B) true).toReal + Q*ε q t N + Q*loss Q q t N L δ := by
  exact native_bound P B keys M q t N L δ terminal hr hs hp adv

end Foundations.ConversationDirectMachine
