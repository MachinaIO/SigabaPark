import Definitions.Def_Foundations_ConversationNativeBound

/-! # Eavesdropping and repeated impersonation with compiled one-view tests

The honest and simulated transcript samplers each use at most N local scalar
draws of t bits modulo q. Single-view security is charged to the constructed
tape tester. The supplied challenge is drawn by the single-view game. -/
namespace Foundations.ConversationIDBounds
open SigabaNeo Cslib Crypto.Protocols.SigmaProtocol Probability SigmaCompose SigmaIdentification
open ConversationNativeBound
open Cslib.Probability.PMF
variable {C X Y T Z S : Type} [Fintype C] [Nonempty C]
variable [Fintype X] [Fintype Y] [Fintype T] [Fintype Z]
variable (P : Protocol C X Y T Z) (keys : PMF (X × Y)) (Q : ℕ)

noncomputable def ε (q t N : ℕ) : ℝ := N*(((2^t%q:ℕ):ℝ)/(2:ℝ)^t)
noncomputable def loss (Q q t N L : ℕ) (δ : ℝ) := δ+2*((Q-1:ℕ)*ε q t N+ε q t L)
noncomputable def real (k : X × Y) := (asSigma P).conversation k.1 k.2
noncomputable def sim (k : X × Y) := simulateConversation P.sim k.2

theorem local_hop (q t N L : ℕ) (δ : ℝ)
    (D : X × Y → RepeatedID.Views C T Z Q → PMF Bool)
    {finish : X × Y → List (T × C × Z) → PMF Bool} (M : Components Q finish)
    (terminal : ∀ k vs,dist (finish k vs) (ComputationalViews.fromList Q (D k) vs) ≤ ε q t L)
    (hr : ∀ k,dist (M.real k) (real P k) ≤ ε q t N)
    (hs : ∀ k,dist (M.sim k) (sim P k) ≤ ε q t N)
    (adv : ∀ i,|(game M keys (real P) i true).toReal-(game M keys (sim P) i true).toReal| ≤ δ) :
    ∀ i<Q, ComputationalViews.hop keys (real P) (sim P) Q D i ≤ loss Q q t N L δ := by
  intro i hi
  exact ConversationNativeBound.terminal_hop M keys (real P) (sim P) _ ⟨i,hi⟩ _ _ δ hr hs terminal (adv _)

theorem eavesdrop (A : Impersonator (Y × RepeatedID.Views C T Z Q) T C Z)
    {finish : X × Y → List (T × C × Z) → PMF Bool} (M : Components Q finish)
    (q t N L : ℕ) (δ : ℝ) (terminal : ∀ k vs,dist (finish k vs)
      (ComputationalViews.fromList Q (ComputationalViews.directTest P Q A k) vs) ≤ ε q t L) (hr : ∀ k,dist (M.real k) (real P k) ≤ ε q t N)
    (hs : ∀ k,dist (M.sim k) (sim P k) ≤ ε q t N)
    (adv : ∀ i,|(game M keys (real P) i true).toReal-(game M keys (sim P) i true).toReal| ≤ δ) :
    ((asSigma P).eavesdropAttack keys Q A true).toReal ≤
      ((asSigma P).directAttack keys (A.withSimulatedViews P.sim) true).toReal + Q*loss Q q t N L δ :=
  ComputationalViews.eavesdrop P keys Q A _ (local_hop P keys Q q t N L δ _ M terminal hr hs adv)

variable [DecidableEq C] {r : ℕ} (start : Y → RepeatedID.Views C T Z Q → PMF S)
variable (A : SigmaImpersonation.Adversary C Y T Z S r)
theorem repeated (sound : P.Sound)
    {finish : X × Y → List (T × C × Z) → PMF Bool} (M : Components Q finish)
    (q t N L : ℕ) (δ : ℝ) (terminal : ∀ k vs,dist (finish k vs)
      (ComputationalViews.fromList Q (ComputationalViews.repeatTest P Q start A k) vs) ≤ ε q t L) (hr : ∀ k,dist (M.real k) (real P k) ≤ ε q t N)
    (hs : ∀ k,dist (M.sim k) (sim P k) ≤ ε q t N)
    (adv : ∀ i,|(game M keys (real P) i true).toReal-(game M keys (sim P) i true).toReal| ≤ δ) :
    let realCoins := RepeatedID.initial keys Q start (real P)
    let simCoins := (keys.map Prod.snd).bind fun y => (RepeatedID.publicStart P Q start y).map (y,·)
    let extracted := (Forking.fork simCoins (SigmaImpersonation.run P A)).map
      (SigmaImpersonation.recover (r:=r) P)
    (Forking.accept realCoins (SigmaImpersonation.run P A) true).toReal ≤
      r/(Fintype.card C : ℝ) + Real.sqrt (r*(extracted.map (SigmaImpersonation.win P) true).toReal)
        + Q*loss Q q t N L δ :=
  ComputationalViews.repeated P keys Q start A sound _ (local_hop P keys Q q t N L δ _ M terminal hr hs adv)

end Foundations.ConversationIDBounds
