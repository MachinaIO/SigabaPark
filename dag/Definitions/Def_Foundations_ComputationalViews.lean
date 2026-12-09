import Definitions.Def_Foundations_TranscriptHybrid
import Definitions.Def_Foundations_RepeatedID
import CslibFrontier.Crypto.Game.Hybrid

/-! # Single-conversation reductions for computationally simulated identification
Boneh–Shoup §20.4.2, p. 841. Honest conversations use a fresh uniform challenge.
Each single-conversation test samples the key pair and fills in the other views.
The repeated attack forks using only the public key and simulated transcripts.
-/
namespace Foundations.ComputationalViews
open Cslib Crypto.Protocols.SigmaProtocol Probability SigmaCompose SigmaIdentification
variable {K V C X Y T Z S : Type}

private theorem tupleDraw {B : Type} (μ : PMF V) (n : ℕ) (f : List V → PMF B) :
    TranscriptHybrid.draws μ n f = (Probability.PMF.iid μ n).bind (fun v => f (List.ofFn v)) := by
  induction n generalizing f with
  | zero => simp [TranscriptHybrid.draws, Probability.PMF.iid]
  | succ n ih =>
    simp only [TranscriptHybrid.draws,Probability.PMF.iid,Probability.PMF.monad_bind_eq_bind,
      PMF.bind_bind,PMF.bind_map, Function.comp_def]
    congr 1
    funext v
    rw [ih]
    simp [List.ofFn_succ]

noncomputable def fromList (Q : ℕ) (D : (Fin Q → V) → PMF Bool) (vs : List V) : PMF Bool :=
  if h : vs.length = Q then D (fun i => vs.get ⟨i.val,by omega⟩) else PMF.pure false

private theorem ofFn (Q : ℕ) (D : (Fin Q → V) → PMF Bool) (v : Fin Q → V) :
    fromList Q D (List.ofFn v) = D v := by simp [fromList]

variable (keys : PMF K) (real sim : K → PMF V) (Q : ℕ) (D : K → (Fin Q → V) → PMF Bool)

noncomputable def hop (i : ℕ) := TranscriptHybrid.advantage keys real sim
  (fun k => fromList Q (D k)) i (Q-(i+1))

theorem tuple_abs (δ : ℝ) (h : ∀ i<Q, hop keys real sim Q D i ≤ δ) :
    |((keys.bind fun k => (Probability.PMF.iid (real k) Q).bind (D k)) true).toReal -
    ((keys.bind fun k => (Probability.PMF.iid (sim k) Q).bind (D k)) true).toReal| ≤ Q*δ := by
  have b := TranscriptHybrid.replacement keys real sim (fun k => fromList Q (D k)) Q δ h
  simpa only [TranscriptHybrid.experiment, TranscriptHybrid.draws,List.append_nil,List.nil_append,
    tupleDraw,ofFn] using b

theorem tuple_bound (δ : ℝ) (h : ∀ i<Q, hop keys real sim Q D i ≤ δ) :
    ((keys.bind fun k => (Probability.PMF.iid (real k) Q).bind (D k)) true).toReal ≤
    ((keys.bind fun k => (Probability.PMF.iid (sim k) Q).bind (D k)) true).toReal + Q*δ := by
  have b := TranscriptHybrid.replacement keys real sim (fun k => fromList Q (D k)) Q δ h
  simp only [TranscriptHybrid.experiment, TranscriptHybrid.draws,List.append_nil,List.nil_append,
    tupleDraw,ofFn] at b
  linarith [le_abs_self (((keys.bind fun k => (Probability.PMF.iid (real k) Q).bind (D k)) true).toReal -
    ((keys.bind fun k => (Probability.PMF.iid (sim k) Q).bind (D k)) true).toReal)]

/-- A single randomized one-query distinguisher. Zero views need no oracle. -/
noncomputable def randomHop (oracle : K → PMF V) : PMF Bool :=
  if h : Q=0 then PMF.pure false else
    letI : NeZero Q := ⟨h⟩
    (Probability.PMF.uniformOfFintype (Fin Q)).bind fun i =>
      TranscriptHybrid.one keys real sim (fun k => fromList Q (D k)) oracle i.val (Q-(i.val+1))

theorem exact_loss :
    ((keys.bind fun k => (Probability.PMF.iid (real k) Q).bind (D k)) true).toReal -
    ((keys.bind fun k => (Probability.PMF.iid (sim k) Q).bind (D k)) true).toReal =
    Q*((randomHop keys real sim Q D real true).toReal-(randomHop keys real sim Q D sim true).toReal) := by
  cases Q with
  | zero => simp [Probability.PMF.iid]
  | succ n =>
    let N := n+1
    let f := fun k => fromList N (D k)
    let H := fun i => TranscriptHybrid.experiment keys real sim f i (N-i)
    have h := Crypto.Game.succProbability_hybrid_average H N N le_rfl
    have h0 (i : Fin N) : H i.val = TranscriptHybrid.one keys real sim f sim i.val (N-(i.val+1)) := by
      unfold H
      rw [← TranscriptHybrid.hop_sim,show N-(i.val+1)+1=N-i.val by have := i.isLt;omega]
    have h1 (i : Fin N) : H (i.val+1) = TranscriptHybrid.one keys real sim f real i.val (N-(i.val+1)) :=
      TranscriptHybrid.hop_real .. 
    simp only [dif_neg (Nat.succ_ne_zero n),randomHop] 
    simp only [if_pos (Fin.isLt _),h0,h1,Crypto.Game.succProbability,ENNReal.coe_toNNReal_eq_toReal] at h
    dsimp only [H] at h
    simp only [Nat.sub_zero,Nat.sub_self,TranscriptHybrid.experiment,TranscriptHybrid.draws,
      List.append_nil,List.nil_append,tupleDraw,f,ofFn] at h
    simp only [show ∀ μ : PMF V,Probability.PMF.iid μ 0=PMF.pure Fin.elim0 from fun _ => rfl,
      PMF.pure_bind,List.ofFn_zero,List.append_nil,ofFn] at h
    linear_combination -h

variable [Fintype C] [Nonempty C]
variable (P : Protocol C X Y T Z) (keyGen : PMF (X × Y)) (Q : ℕ)

open Classical in
noncomputable def challengeGame (D : X × Y → RepeatedID.Views C T Z Q → PMF Bool) (b : Bool) : PMF Bool :=
  if h : Q=0 then PMF.pure false else
    letI : NeZero Q := ⟨h⟩
    (Probability.PMF.uniformOfFintype (Fin Q)).bind fun i => keyGen.bind fun k =>
      if P.rel k.1 k.2 then
        let real := (asSigma P).conversation k.1 k.2
        let sim := simulateConversation P.sim k.2
        TranscriptHybrid.draws real i.val fun xs =>
          (if b then sim else real).bind fun v => TranscriptHybrid.draws sim (Q-(i.val+1)) fun ys =>
            fromList Q (D k) (xs++v::ys)
      else PMF.pure false

theorem challenge_eq (valid : ∀ k∈keyGen.support,P.rel k.1 k.2)
    (D : X × Y → RepeatedID.Views C T Z Q → PMF Bool) (b : Bool) :
    let real := fun k : X × Y => (asSigma P).conversation k.1 k.2
    let sim := fun k : X × Y => simulateConversation P.sim k.2
    challengeGame P keyGen Q D b = randomHop keyGen real sim Q D (fun k => if b then sim k else real k) := by
  classical
  dsimp only
  by_cases h : Q=0
  · simp [challengeGame,randomHop,h]
  · simp only [challengeGame,randomHop,dif_neg h,TranscriptHybrid.one]
    congr 1
    funext i
    apply Probability.PMF.bind_congr_on_support
    intro k hk
    simp only [if_pos (valid k hk)]

noncomputable def directTest (A : Impersonator (Y × RepeatedID.Views C T Z Q) T C Z)
    (k : X × Y) (v : RepeatedID.Views C T Z Q) : PMF Bool := do
  let ts ← A.commit (k.2,v)
  let c ← Probability.PMF.uniformOfFintype C
  let z ← A.respond ts.2 c
  return (asSigma P).verify k.2 ts.1 c z

theorem eavesdrop (A : Impersonator (Y × RepeatedID.Views C T Z Q) T C Z) (δ : ℝ)
    (single : ∀ i<Q, hop keyGen (fun k => (asSigma P).conversation k.1 k.2)
      (fun k => simulateConversation P.sim k.2) Q (directTest P Q A) i ≤ δ) :
    ((asSigma P).eavesdropAttack keyGen Q A true).toReal ≤
    ((asSigma P).directAttack keyGen (A.withSimulatedViews P.sim) true).toReal + Q*δ := by
  simpa only [eavesdropAttack,directAttack,Impersonator.withSimulatedViews,directTest,
    Probability.PMF.monad_bind_eq_bind,PMF.bind_bind] using
    tuple_bound _ _ _ _ (fun k v => directTest P Q A k v) δ single

theorem eavesdrop_exact (A : Impersonator (Y × RepeatedID.Views C T Z Q) T C Z) :
    let real := fun k : X × Y => (asSigma P).conversation k.1 k.2
    let sim := fun k : X × Y => simulateConversation P.sim k.2
    let B := randomHop keyGen real sim Q (fun k v => directTest P Q A k v)
    ((asSigma P).eavesdropAttack keyGen Q A true).toReal =
      ((asSigma P).directAttack keyGen (A.withSimulatedViews P.sim) true).toReal +
      Q*((B real true).toReal-(B sim true).toReal) := by
  dsimp only
  apply sub_eq_iff_eq_add'.mp
  simpa only [eavesdropAttack,directAttack,Impersonator.withSimulatedViews,directTest,
    Probability.PMF.monad_bind_eq_bind,PMF.bind_bind] using
    exact_loss keyGen (fun k => (asSigma P).conversation k.1 k.2)
      (fun k => simulateConversation P.sim k.2) Q (fun k v => directTest P Q A k v)

variable [DecidableEq C] {r : ℕ}
variable (start : Y → RepeatedID.Views C T Z Q → PMF S)
variable (A : SigmaImpersonation.Adversary C Y T Z S r)

noncomputable def repeatTest (k : X × Y) (v : RepeatedID.Views C T Z Q) : PMF Bool := do
  let s ← start k.2 v
  let h ← Probability.PMF.uniformOfFintype (Fin r → C)
  return (SigmaImpersonation.run P A (k.2,s) h).1.isSome

theorem repeated (hs : P.Sound) (δ : ℝ)
    (single : ∀ i<Q, hop keyGen (fun k => (asSigma P).conversation k.1 k.2)
      (fun k => simulateConversation P.sim k.2) Q (repeatTest P Q start A) i ≤ δ) :
    let realCoins := RepeatedID.initial keyGen Q start (fun k => (asSigma P).conversation k.1 k.2)
    let simCoins := (keyGen.map Prod.snd).bind fun y =>
      (RepeatedID.publicStart P Q start y).map (y,·)
    let extracted := (Forking.fork simCoins (SigmaImpersonation.run P A)).map
      (SigmaImpersonation.recover (r:=r) P)
    (Forking.accept realCoins (SigmaImpersonation.run P A) true).toReal ≤
      r / (Fintype.card C : ℝ) + Real.sqrt (r * (extracted.map (SigmaImpersonation.win P) true).toReal) + Q*δ := by
  dsimp only
  let simCoins := (keyGen.map Prod.snd).bind fun y =>
    (RepeatedID.publicStart P Q start y).map (y,·)
  have hb := Forking.le_add_sqrt_fork simCoins (SigmaImpersonation.run P A)
  rw [← SigmaImpersonation.fork_game P A hs simCoins] at hb
  refine (le_trans ?_ (add_le_add_left hb ((Q:ℝ)*δ)))
  simpa only [Forking.accept,simCoins,RepeatedID.initial,RepeatedID.publicStart,repeatTest,
    Probability.PMF.monad_bind_eq_bind,PMF.bind_bind,PMF.bind_map,PMF.map_bind,Function.comp_def] using
    tuple_bound _ _ _ _ (fun k v => repeatTest P Q start A k v) δ single

theorem repeated_single (hs : P.Sound) :
    let real := fun k : X × Y => (asSigma P).conversation k.1 k.2
    let sim := fun k : X × Y => simulateConversation P.sim k.2
    let B := randomHop keyGen real sim Q (fun k v => repeatTest P Q start A k v)
    let realCoins := RepeatedID.initial keyGen Q start real
    let simCoins := (keyGen.map Prod.snd).bind fun y =>
      (RepeatedID.publicStart P Q start y).map (y,·)
    let extracted := (Forking.fork simCoins (SigmaImpersonation.run P A)).map
      (SigmaImpersonation.recover (r:=r) P)
    (Forking.accept realCoins (SigmaImpersonation.run P A) true).toReal ≤
      r / (Fintype.card C : ℝ) + Real.sqrt (r*(extracted.map (SigmaImpersonation.win P) true).toReal) +
        Q*((B real true).toReal-(B sim true).toReal) := by
  intro real sim B realCoins simCoins extracted
  have hb := Forking.le_add_sqrt_fork simCoins (SigmaImpersonation.run P A)
  rw [← SigmaImpersonation.fork_game P A hs simCoins] at hb
  refine le_trans ?_ (add_le_add_left hb _)
  apply le_of_eq
  apply sub_eq_iff_eq_add'.mp
  simpa only [Forking.accept,B,realCoins,simCoins,RepeatedID.initial,RepeatedID.publicStart,repeatTest,
    Probability.PMF.monad_bind_eq_bind,PMF.bind_bind,PMF.bind_map,PMF.map_bind,Function.comp_def] using
    exact_loss keyGen real sim Q (fun k v => repeatTest P Q start A k v)

omit [DecidableEq C] in
theorem eavesdrop_game (valid : ∀ k∈keyGen.support,P.rel k.1 k.2)
    (A : Impersonator (Y × RepeatedID.Views C T Z Q) T C Z) :
    let B := challengeGame P keyGen Q (directTest P Q A)
    ((asSigma P).eavesdropAttack keyGen Q A true).toReal =
      ((asSigma P).directAttack keyGen (A.withSimulatedViews P.sim) true).toReal +
      Q*((B false true).toReal-(B true true).toReal) := by
  dsimp only
  rw [challenge_eq _ _ _ valid,challenge_eq _ _ _ valid]
  exact eavesdrop_exact P keyGen Q A

theorem repeated_game (hs : P.Sound) (valid : ∀ k∈keyGen.support,P.rel k.1 k.2) :
    let B := challengeGame P keyGen Q (repeatTest P Q start A)
    let realCoins := RepeatedID.initial keyGen Q start (fun k => (asSigma P).conversation k.1 k.2)
    let simCoins := (keyGen.map Prod.snd).bind fun y =>
      (RepeatedID.publicStart P Q start y).map (y,·)
    let extracted := (Forking.fork simCoins (SigmaImpersonation.run P A)).map
      (SigmaImpersonation.recover (r:=r) P)
    (Forking.accept realCoins (SigmaImpersonation.run P A) true).toReal ≤
      r / (Fintype.card C : ℝ) + Real.sqrt (r*(extracted.map (SigmaImpersonation.win P) true).toReal) +
        Q*((B false true).toReal-(B true true).toReal) := by
  dsimp only
  rw [challenge_eq _ _ _ valid,challenge_eq _ _ _ valid]
  exact repeated_single P keyGen Q start A hs

end Foundations.ComputationalViews
