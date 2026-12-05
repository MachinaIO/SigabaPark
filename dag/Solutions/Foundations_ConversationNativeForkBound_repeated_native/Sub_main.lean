import Definitions.Def_Foundations_ConversationNativeForkBound

namespace Foundations.ConversationNativeForkBound
open Cslib SigabaNeo Probability Probability.PMF Crypto.Protocols.SigmaProtocol
open SigmaCompose SigmaIdentification ConversationNativeBound ConversationIDBounds Turing.MultiTapeTM
variable {C X Y T Z S : Type} [Fintype C] [Nonempty C] [DecidableEq C]
variable [Fintype X] [Fintype Y] [Fintype T] [Fintype Z] [Fintype S]
variable (P : Protocol C X Y T Z) (keys : PMF (X × Y)) (Q : ℕ)
variable {q r t : ℕ} [NeZero q] (e : ZMod q ≃ C) (start : Y → RepeatedID.Views C T Z Q → PMF S)
variable (A : SigmaImpersonation.Adversary C Y T Z S r)
variable (F : ConversationForkTape.Ports r t e (SigmaImpersonation.run P A) (SigmaImpersonation.recover (r:=r) P))
variable {kw : Y → List Bool} {vw : T × C × Z → List Bool} {localSim : Y → PMF (T × C × Z)}
variable (N : ConversationPublicStart.Samplers F Q kw vw localSim
  (fun y v => (start y v).map (y,·)))


theorem _root_.solution (sound : P.Sound)
    {finish : X × Y → List (T × C × Z) → PMF Bool} (M : Components Q finish)
    (draws testDraws : ℕ) (δ : ℝ)
    (terminal : ∀ k vs,dist (finish k vs) (ComputationalViews.fromList Q (ComputationalViews.repeatTest P Q start A k) vs) ≤ ε q t testDraws) (hr : ∀ k,dist (M.real k) (real P k) ≤ ε q t draws)
    (hs : ∀ k,dist (M.sim k) (sim P k) ≤ ε q t draws)
    (hp : ∀ y,dist (localSim y) (simulateConversation P.sim y) ≤ ε q t draws)
    (adv : ∀ i,|(game M keys (real P) i true).toReal-(game M keys (sim P) i true).toReal| ≤ δ) :
    let realCoins := RepeatedID.initial keys Q start (real P)
    let nativeWin := ((output P keys Q e start A F N).map (SigmaImpersonation.win P) true).toReal
    (Forking.accept realCoins (SigmaImpersonation.run P A) true).toReal ≤
      r/(Fintype.card C : ℝ) + Real.sqrt (r*(nativeWin+
        (Q*ε q t draws+(r+r:ℕ)*(((2^t%q:ℕ):ℝ)/(2:ℝ)^t)))) + Q*loss Q q t draws testDraws δ := by
  exact bound P keys Q e start A F N sound M draws testDraws δ terminal hr hs hp adv

end Foundations.ConversationNativeForkBound
