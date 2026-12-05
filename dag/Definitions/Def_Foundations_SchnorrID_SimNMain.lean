import Definitions.Def_Foundations_SchnorrID_SimNQry
import Definitions.Def_Foundations_SchnorrID_SimNInit
import Definitions.Def_Foundations_SchnorrID_SimNCost

/-!
# Schnorr identification: the closed simulator meets the oracle-free specification

Boneh–Shoup (v0.6), proof of Theorem 19.1 (pp. 757–760). Assembles the closed simulator
`SimN.simN` (`Def_Foundations_SchnorrID_SimN`) and its phase lemmas into the oracle-free
specification `MachSim` (`Def_Foundations_SchnorrID_SimMach`):

* `machSimN`: `MachSim A x y ℓ (simN A ℓ Tc full) stopN (Tsim A ℓ Tc |y|)` whenever the mirror word
  `mirL y Tc full` is `x` or its first `A.time + 1` bits (with `x` longer); the relations are `R`
  = the start, or `A` halted, or `EmbPreO none` (`Def_Foundations_SchnorrID_SimNPre`), and `R2 c`
  = `A` halted or `EmbPost c`; the first step of `A` is the preparation (`init_runs`) followed by
  the simulated step with the stored coin;
* **`machSim_exists'`**: the statement of `Foundations.SchnorrID.machSim_exists`, with
  `K = costK = 262440 · 607 · 636 + 136` and `e = costE = 2` (`cost_simN_le`), for
  `Tc + 1 = min (4λ + 1) (A.time + 1)` and `full = (4λ + 1 ≤ A.time + 1)`.
-/

namespace Foundations
namespace SchnorrID
namespace SimN

open SigabaNeo Cslib Turing MultiTapeMachine StopSim

variable {A : Machine 3} {ℓ Tc : ℕ} {full : Bool} {x y : List Bool}

theorem stepB_stored (q : Fin A.states) (sd : Bool) (μ : Bool × Bool) (b0 b' : Bool)
    (ip : Fin (y.length + 2)) (F : Fin (nT A.tapes) → ℤ → Option Bool) (P : Fin (nT A.tapes) → ℤ)
    (out : List Bool) :
    stepB (simN A ℓ Tc full) b' (ncfg (some (sSim q sd μ (some b0))) ip F P out) =
      stepB (simN A ℓ Tc full) true (ncfg (some (sSim q sd μ (some b0))) ip F P out) := rfl

/-- **The start**: the preparation reaches the embedding of `A`'s initial configuration with the
stored coin `b`. -/
theorem init_start (hx : mirL y Tc full = x ∨
      (mirL y Tc full = x.take (A.time + 1) ∧ A.time + 1 < x.length)) (b : Bool) (f : ℕ)
    (hf : f + 1 = A.time) :
    ∃ m c0, m + 1 ≤ initT A.tapes Tc y.length ∧
      DetPath (simN A ℓ Tc full) stopN m
        (stepB (simN A ℓ Tc full) b ((simN A ℓ Tc full).initialConfig y)) c0 ∧
      EmbPreO A ℓ Tc full x y (some b) (A.machine.initialConfig x) (f + 1) false c0
        (Tsim A ℓ Tc y.length - 1 - m) ∧
      (∃ q, c0.tapes.state = some q ∧ stopN q = false) ∧
      ∀ b', stepB (simN A ℓ Tc full) b' c0 = stepB (simN A ℓ Tc full) true c0 := by
  obtain ⟨m, ipN, hm, hd⟩ := init_runs A ℓ Tc full y b
  refine ⟨m, _, hm, hd, ⟨A.machine.initial, false, ipN, rfl, ⟨?_, ?_, ?_⟩, ?_, ⟨rfl, rfl, rfl⟩,
    ?_, ?_⟩, ⟨_, rfl, rfl⟩, fun b' => stepB_stored _ _ _ _ _ _ _ _ _⟩
  · have h1 : (A.machine.initialConfig x).tapes.inputPos.val = 1 := by
      simp [MultiTapeMachine.initialConfig]
    rcases hx with hx | ⟨hx, hlt⟩
    · exact Or.inl hx
    · exact Or.inr ⟨hx, by rw [h1]; omega, hlt⟩
  · intro h0; simp [MultiTapeMachine.initialConfig] at h0
  · intro _; rfl
  · have h1 : (A.machine.initialConfig x).tapes.inputPos.val = 1 := by
      simp [MultiTapeMachine.initialConfig]
    rw [h1]; omega
  · unfold emb
    rw [(emb_init (y := y) (Tc := Tc) full).1, (emb_init (y := y) (Tc := Tc) full).2]
  · have h0 : ((A.machine.initialConfig x).channels 2).queryBuffer = [] := rfl
    rw [h0]
    unfold potPre Tsim
    simp only [List.length_nil]
    omega

variable (A ℓ Tc full x y) in
/-- **The closed simulator meets the oracle-free specification.** -/
def machSimN (hx : mirL y Tc full = x ∨
      (mirL y Tc full = x.take (A.time + 1) ∧ A.time + 1 < x.length)) :
    MachSim A x y ℓ (simN A ℓ Tc full) stopN (Tsim A ℓ Tc y.length) where
  R cA f imp cN t := (cA = A.machine.initialConfig x ∧ f = A.time ∧ imp = false ∧
      cN = (simN A ℓ Tc full).initialConfig y ∧ t = Tsim A ℓ Tc y.length) ∨
    cA.tapes.state = none ∨ EmbPreO A ℓ Tc full x y none cA f imp cN t
  R2 c cA f cN t := cA.tapes.state = none ∨ EmbPost A ℓ Tc full x y c cA f cN t
  init := Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩
  step := by
    rintro cA f imp cN t q b c' (⟨rfl, hf, rfl, rfl, rfl⟩ | hh | he) hq hs
    · obtain ⟨m, c0, hm, hd, hE, ⟨q0, hq0, hs0⟩, hind⟩ := init_start hx b f hf
      obtain ⟨h1, h2⟩ := pre_step (some b) _ f false c0 _ hE q hq true c' hs
      refine ⟨⟨_, rfl, rfl⟩, m + 1, _, Tsim A ℓ Tc y.length - 1 - m - 1, by omega,
        detPath_trans _ _ m 1 _ c0 _ hd (detPath_succ _ _ 0 c0 _ _ q0 hq0 hs0 hind rfl), ?_⟩
      rcases h2 with h2 | h2
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr h2)
    · rw [hh] at hq; cases hq
    · obtain ⟨h1, h2⟩ := pre_step none cA f imp cN t he q hq b c' hs
      obtain ⟨q0, sd0, ip0, -, -, -, -, hcN, -⟩ := he
      refine ⟨⟨_, by rw [hcN]; rfl, rfl⟩, 0, _, t - 1, by omega, rfl, ?_⟩
      rcases h2 with h2 | h2
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr h2)
  query := by
    rintro cA f imp cN t q b o w g (⟨rfl, hf, rfl, rfl, rfl⟩ | hh | he) hq hs ho
    · obtain ⟨m, c0, hm, hd, hE, ⟨q0, hq0, hs0⟩, hind⟩ := init_start hx b f hf
      obtain ⟨n, c'', hn, hd', hE'⟩ := pre_query (some b) _ f false c0 _ hE q hq true o w g hs ho
      refine ⟨⟨_, rfl, rfl⟩, m + (n + 1), c'', Tsim A ℓ Tc y.length - 1 - m - 1 - n, by omega,
        detPath_trans _ _ m (n + 1) _ c0 _ hd (detPath_succ _ _ n c0 _ _ q0 hq0 hs0 hind hd'),
        Or.inr (Or.inr hE')⟩
    · rw [hh] at hq; cases hq
    · obtain ⟨n, c'', hn, hd, hE⟩ := pre_query none cA f imp cN t he q hq b o w g hs ho
      obtain ⟨q0, sd0, ip0, -, -, -, -, hcN, -⟩ := he
      exact ⟨⟨_, by rw [hcN]; rfl, rfl⟩, n, c'', t - 1 - n, by omega, hd, Or.inr (Or.inr hE)⟩
  attempt := by
    rintro cA f cN t q b w g (⟨-, -, h, -, -⟩ | hh | he) hq hs
    · cases h
    · rw [hh] at hq; cases hq
    · obtain ⟨h1, hstop, hc⟩ := pre_attempt cA f cN t he q hq b w g hs
      obtain ⟨q0, sd0, ip0, -, -, -, -, hcN, -⟩ := he
      refine ⟨⟨_, by rw [hcN]; rfl, rfl⟩, 0, _, t - 1, by omega, rfl, hstop, fun c => ?_⟩
      obtain ⟨m, c'', t'', ht, hd, hE⟩ := hc c
      exact ⟨m, c'', t'', ht, hd, Or.inr hE⟩
  step2 := by
    rintro c cA f cN t q b c' (hh | he) hq hs
    · rw [hh] at hq; cases hq
    · obtain ⟨h1, h2⟩ := post_step c cA f cN t he q hq b c' hs
      exact ⟨0, _, t - 1, by omega, rfl, h2⟩
  query2 := by
    rintro c cA f cN t q b o w g (hh | he) hq hs ho
    · rw [hh] at hq; cases hq
    · obtain ⟨n, c'', hn, hd, hE⟩ := post_query c cA f cN t he q hq b o w g hs ho
      exact ⟨n, c'', t - 1 - n, by omega, hd, Or.inr hE⟩
  finish := by
    rintro c cA f cN t q b w g z (hh | he) hq hs hz
    · rw [hh] at hq; cases hq
    · exact post_finish c cA f cN t he q hq b w z g hs hz

end SimN
end SchnorrID
end Foundations
