import Definitions.Def_Foundations_ConversationPublicCost

/-! # Repeated impersonation bounded by a public-key witness-extraction machine -/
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

noncomputable def output := (keys.map Prod.snd).bind fun y =>
  ((ConversationPublicStart.machine F N).run (encodeTuple [kw y,[]])).map F.read

theorem extraction (err : ℝ)
    (hs : ∀ y,dist (localSim y) (simulateConversation P.sim y) ≤ err) :
    let coins := (keys.map Prod.snd).bind fun y => (RepeatedID.publicStart P Q start y).map (y,·)
    dist (output P keys Q e start A F N)
      ((Forking.fork coins (SigmaImpersonation.run P A)).map (SigmaImpersonation.recover (r:=r) P)) ≤
      Q*err+(r+r:ℕ)*(((2^t%q:ℕ):ℝ)/(2:ℝ)^t) := by
  intro coins
  let target := fun y => (iid (simulateConversation P.sim y) Q).bind fun v =>
    ((start y v).map (y,·)).bind fun s =>
      (Forking.fork (PMF.pure s) (SigmaImpersonation.run P A)).map (SigmaImpersonation.recover (r:=r) P)
  have eq : (keys.map Prod.snd).bind target =
      (Forking.fork coins (SigmaImpersonation.run P A)).map (SigmaImpersonation.recover (r:=r) P) := by
    simp [coins,target,RepeatedID.publicStart,Forking.fork,monad_bind_eq_bind,monad_pure_eq_pure,
      PMF.map_bind,PMF.bind_bind,PMF.bind_map,Function.comp_def]
  rw [←eq]
  apply ConversationHybridError.mix
  intro y
  exact ConversationPublicStart.law F N y _ err (hs y)

theorem bound (sound : P.Sound)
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
  intro realCoins nativeWin
  have h := ConversationIDBounds.repeated P keys Q start A sound M q t draws testDraws δ terminal hr hs adv
  have d := extraction P keys Q e start A F N _ hp
  have hd := (dist_map_le _ _ (SigmaImpersonation.win P)).trans d
  have event := (abs_toOuterMeasure_toReal_sub_le_dist _ _ {true}).trans hd
  simp only [PMF.toOuterMeasure_apply_singleton] at event
  have v := (abs_le.mp event).1
  apply h.trans
  gcongr
  linarith

end Foundations.ConversationNativeForkBound
