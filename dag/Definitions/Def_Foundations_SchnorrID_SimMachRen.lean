import Definitions.Def_Foundations_SchnorrID_SimMach

/-!
# Renaming the states of a closed simulator

Support for `Foundations.SchnorrID.simSpec_exists` (Boneh–Shoup v0.6, proof of Theorem 19.1).
`SimSpec` asks for a closed machine with states `Fin n`; a simulator is naturally built over a
structured finite state type `S`. This file renames the states along `e : S ≃ Fin n`
(`renPTM N e`) and shows that the steps, the coin-independent paths (`DetPath`), the matched steps
(`StopSim.Reach`, `StopSim.ReachC`) and the oracle-free specification `MachSim` are transported
(`MachSim.ren`), with the same cost (`cost_ofPTM_ren`). Nothing here is specific to Schnorr except
`MachSim` itself.
-/

namespace Foundations
namespace SchnorrID

open SigabaNeo Cslib Turing MultiTapeMachine StopSim

section Ren

variable {k n : ℕ} {S : Type} {y : List Bool}

/-- The closed machine with its states renamed along `e`. -/
def renPTM (N : MultiTapePTM k Bool S) (e : S ≃ Fin n) : MultiTapePTM k Bool (Fin n) where
  initial := e N.initial
  tr q a w ans := fun b => (N.tr (e.symm q) a w ans b).mapState e

variable (N : MultiTapePTM k Bool S) (e : S ≃ Fin n)

theorem initialConfig_ren :
    (renPTM N e).initialConfig y = (N.initialConfig y).mapState e := rfl

theorem stepB_ren (b : Bool) (c : Config k Bool S Empty y) :
    stepB (renPTM N e) b (c.mapState e) = (stepB N b c).mapState e := by
  unfold stepB MultiTapeMachine.step
  rcases hs : c.tapes.state with _ | s
  · simp [hs]
  · have hs' : (c.mapState e).tapes.state = some (e s) := by simp [hs]
    simp only [hs']
    simp only [MultiTapePTM.withCoin, renPTM, Equiv.symm_apply_apply]
    have h1 : (c.mapState e).tapes.inputSymbol = c.tapes.inputSymbol := rfl
    have h2 : (c.mapState e).tapes.workTapeSymbols = c.tapes.workTapeSymbols := rfl
    have h3 : (c.mapState e).answerSymbols = c.answerSymbols := rfl
    rw [h1, h2, h3]
    rcases N.tr s c.tapes.inputSymbol c.tapes.workTapeSymbols c.answerSymbols b with
      ⟨a, sy, mv⟩ | ⟨o, _⟩
    · rfl
    · exact o.elim

theorem runClosed_ren (cs : List Bool) (c : Config k Bool S Empty y) :
    (renPTM N e).runClosedConfigFromCoins cs (c.mapState e) =
      (N.runClosedConfigFromCoins cs c).mapState e := by
  induction cs generalizing c with
  | nil => rfl
  | cons b cs ih =>
    simp only [MultiTapePTM.runClosedConfigFromCoins, List.foldl_cons] at ih ⊢
    have h1 : ((renPTM N e).withCoin b).step (c.mapState e) =
        ((N.withCoin b).step c).mapState e := stepB_ren N e b c
    rw [h1]
    exact ih _

theorem detPath_ren {stop : S → Bool} {stop' : Fin n → Bool} (hs : ∀ q, stop' (e q) = stop q) :
    ∀ (m : ℕ) (c c' : Config k Bool S Empty y), DetPath N stop m c c' →
      DetPath (renPTM N e) stop' m (c.mapState e) (c'.mapState e) := by
  intro m
  induction m with
  | zero => intro c c' h; rw [DetPath] at h ⊢; rw [h]
  | succ m ih =>
    intro c c' ⟨⟨q, hq, hst⟩, hd, hp⟩
    refine ⟨⟨e q, by simp [hq], by rw [hs]; exact hst⟩, ?_, ?_⟩
    · rw [stepB_ren, stepB_ren, hd]
    · rw [stepB_ren]; exact ih _ _ hp

theorem reach_ren {stop : S → Bool} {stop' : Fin n → Bool} (hs : ∀ q, stop' (e q) = stop q)
    {c : Config k Bool S Empty y} {t : ℕ} {b : Bool} {P : Config k Bool S Empty y → ℕ → Prop}
    (h : Reach N stop c t b P) :
    Reach (renPTM N e) stop' (c.mapState e) t b fun c' t' => ∃ d, c' = d.mapState e ∧ P d t' := by
  obtain ⟨⟨q, hq, hst⟩, m, c', t', ht, hd, hp⟩ := h
  refine ⟨⟨e q, by simp [hq], by rw [hs]; exact hst⟩, m, c'.mapState e, t', ht, ?_, c', rfl, hp⟩
  rw [stepB_ren]; exact detPath_ren N e hs m _ _ hd

theorem reachC_ren {c : Config k Bool S Empty y} {t : ℕ} {b : Bool}
    {P : Config k Bool S Empty y → ℕ → Prop} (h : ReachC N c t b P) :
    ReachC (renPTM N e) (c.mapState e) t b fun c' t' => ∃ d, c' = d.mapState e ∧ P d t' := by
  obtain ⟨m, c', t', ht, hd, hp⟩ := h
  refine ⟨m, c'.mapState e, t', ht, ?_, c', rfl, hp⟩
  rw [stepB_ren]; exact detPath_ren N e (fun _ => rfl) m _ _ hd

/-- **Renaming keeps the cost.** -/
theorem cost_ofPTM_ren [Fintype S] (T : ℕ) :
    (Machine.ofPTM (renPTM N e) T).cost = (Machine.ofPTM N T).cost := by
  have h : Nat.card (Fin n) = Nat.card S := (Nat.card_congr e).symm
  simp only [Machine.cost, Machine.descLen, Machine.ofPTM, h]

end Ren

/-- **The oracle-free specification is invariant under renaming the states.** -/
def MachSim.ren {k n : ℕ} {S : Type} {A : Machine 3} {x y : List Bool} {ℓ : ℕ}
    {N : MultiTapePTM k Bool S} {stop : S → Bool} {T : ℕ} (h : MachSim A x y ℓ N stop T)
    (e : S ≃ Fin n) : MachSim A x y ℓ (renPTM N e) (fun q => stop (e.symm q)) T where
  R cA f imp cN' t := ∃ cN, cN' = cN.mapState e ∧ h.R cA f imp cN t
  R2 c cA f cN' t := ∃ cN, cN' = cN.mapState e ∧ h.R2 c cA f cN t
  init := ⟨_, initialConfig_ren N e, h.init⟩
  step := by
    rintro cA f imp _ t q b c' ⟨cN, rfl, hr⟩ hq hs
    exact reach_ren N e (fun q => by simp) (h.step cA f imp cN t q b c' hr hq hs)
  query := by
    rintro cA f imp _ t q b o w g ⟨cN, rfl, hr⟩ hq hs ho
    exact reach_ren N e (fun q => by simp) (h.query cA f imp cN t q b o w g hr hq hs ho)
  attempt := by
    rintro cA f _ t q b w g ⟨cN, rfl, hr⟩ hq hs
    refine reach_mono _ (reach_ren N e (fun q => by simp) (h.attempt cA f cN t q b w g hr hq hs)) ?_
    rintro _ t' ⟨d, rfl, ⟨q', hq', hst⟩, hc⟩
    refine ⟨⟨e q', by simp [hq'], by simpa using hst⟩, fun c => ?_⟩
    obtain ⟨m, c'', t'', ht, hd, hr2⟩ := hc c
    refine ⟨m, c''.mapState e, t'', ht, ?_, c'', rfl, hr2⟩
    rw [runClosed_ren]
    exact detPath_ren N e (fun _ => rfl) m _ _ hd
  step2 := by
    rintro c cA f _ t q b c' ⟨cN, rfl, hr⟩ hq hs
    exact reachC_ren N e (h.step2 c cA f cN t q b c' hr hq hs)
  query2 := by
    rintro c cA f _ t q b o w g ⟨cN, rfl, hr⟩ hq hs ho
    exact reachC_ren N e (h.query2 c cA f cN t q b o w g hr hq hs ho)
  finish := by
    rintro c cA f _ t q b w g z ⟨cN, rfl, hr⟩ hq hs hz
    refine reachC_mono _ (reachC_ren N e (h.finish c cA f cN t q b w g z hr hq hs hz)) ?_
    rintro _ t' ⟨d, rfl, hh, ho, hf⟩
    exact ⟨by simp [hh], ho, hf⟩

end SchnorrID
end Foundations
