import Definitions.Def_Foundations_CramerShoup_FlagSum

/-!
# The Cramer–Shoup scheme `E_CS`: what the adversary's view depends on

Support for the information-theoretic steps of Boneh–Shoup (v0.6), Theorem 12.9 (Lemmas 12.6 and
12.8, p. 486–488, used in (12.27) and (12.28), p. 492–493), on the games of
`Def_Foundations_Impl_CramerShoup` with the rules `dqL` (Games 5–7):

* **Splitting the key law** (`restOf`, `restLaw_eq`): the rest of the key is `s`, the pair
  `(σ, τ)` and the quadruple `(σ₁, τ₁, σ₂, τ₂)`, drawn from laws that the proofs replace
  separately (`pairL`, `quadL`).
* **Domination** (`Dom`): `μ ≤ c · ν` pointwise is kept by binds and maps, multiplies along
  products (`dom_quadL`: `c⁴` for four exponents, `dom_pairL`: `c²`), and bounds every
  probability (`dom_outer`).
* **The view** (`dqL_congr`, `run_congr`): with the rules `dqL`, which reject every query off
  `L_u`, the run depends on the key only through `s`, the exponents of `h, h₁, h₂` (the public
  key) and the challenge's `z'`: on `L_u`, `f(v̂, ŵ) = v̂^{log_g h}` and
  `f'(v̂, ŵ, ρ̂) = v̂^{log_g h₁ + ρ̂ log_g h₂}` (`hE_mul`, `h12E_mul`).
* **The flag of `badL`** (`hybO_flag_form`): the challenger with a flag answers as the challenger
  without one and only raises the flag (the form of `CSKit.flag_sum_le`).
-/

namespace Foundations

open SigabaNeo Cslib DLog NumberKit
open scoped ENNReal

namespace CramerShoup

variable (C : Comp)

/-! ### Splitting the key law -/

/-- The rest of the key from `s`, `(σ, τ)` and `(σ₁, τ₁, σ₂, τ₂)`. -/
def mk (s : List Bool) (σ τ : ℕ) (x : ℕ × ℕ × ℕ × ℕ) : Rest :=
  ⟨s, σ, τ, x.1, x.2.1, x.2.2.1, x.2.2.2⟩

/-- Two independent draws from `D`. -/
noncomputable def pairL (D : PMF ℕ) : PMF (ℕ × ℕ) :=
  D.bind fun a => D.bind fun b => PMF.pure (a, b)

/-- Four independent draws from `D`. -/
noncomputable def quadL (D : PMF ℕ) : PMF (ℕ × ℕ × ℕ × ℕ) :=
  D.bind fun a => D.bind fun b => D.bind fun c => D.bind fun d => PMF.pure (a, b, c, d)

/-- The rest of the key with `(σ, τ) ← P2` and `(σ₁, τ₁, σ₂, τ₂) ← Q4`. -/
noncomputable def restOf (P2 : PMF (ℕ × ℕ)) (Q4 : PMF (ℕ × ℕ × ℕ × ℕ)) : PMF Rest :=
  (uniformWord C.pH.keyLen).bind fun s => P2.bind fun st => Q4.map (mk s st.1 st.2)

theorem restLaw_eq (D : PMF ℕ) : restLaw C D = restOf C (pairL D) (quadL D) := by
  unfold restLaw restOf pairL quadL
  simp [PMF.map_bind, PMF.bind_bind, PMF.pure_bind, mk]

/-- A game with an arbitrary law of the rest of the key. -/
noncomputable def gameR (b : Bool) (A : Machine 2) (Dα Dβ : PMF ℕ) (Γ : ℕ → ℕ → PMF ℕ)
    (RL : PMF Rest) (kz : Rest → ℕ → ℕ → PMF (List Bool))
    (dq : ℕ → Rest → ℕ → ℕ → List Bool → PMF (List Bool))
    (bad : ℕ → Rest → ℕ → ℕ → List Bool → Prop) :
    PMF (List Bool × (List (List Bool) × Bool)) :=
  Dα.bind fun α => Dβ.bind fun β => (Γ α β).bind fun γ => RL.bind fun R =>
    (kz R β γ).bind fun k => run C b A α R β γ k (dq α R β γ) (bad α R β γ)

theorem game_eq_gameR (b : Bool) (A : Machine 2) (Dα Dβ : PMF ℕ) (Γ : ℕ → ℕ → PMF ℕ)
    (D : PMF ℕ) (kz : Rest → ℕ → ℕ → PMF (List Bool))
    (dq : ℕ → Rest → ℕ → ℕ → List Bool → PMF (List Bool))
    (bad : ℕ → Rest → ℕ → ℕ → List Bool → Prop) :
    game C b A Dα Dβ Γ D kz dq bad =
      gameR C b A Dα Dβ Γ (restOf C (pairL D) (quadL D)) kz dq bad := by
  rw [← restLaw_eq]; rfl

/-! ### Domination -/

/-- `μ ≤ c · ν` pointwise. -/
def Dom {X : Type} (c : ℝ≥0∞) (μ ν : PMF X) : Prop := ∀ a, μ a ≤ c * ν a

theorem dom_refl {X : Type} (μ : PMF X) : Dom 1 μ μ := fun a => by rw [one_mul]

theorem dom_bind_left {X Y : Type} {c : ℝ≥0∞} {μ ν : PMF X} (h : Dom c μ ν) (K : X → PMF Y) :
    Dom c (μ.bind K) (ν.bind K) := by
  intro y
  rw [PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum fun a => by rw [← mul_assoc]; exact mul_le_mul' (h a) le_rfl

theorem dom_bind_right {X Y : Type} {c : ℝ≥0∞} (μ : PMF X) {K K' : X → PMF Y}
    (h : ∀ a, Dom c (K a) (K' a)) : Dom c (μ.bind K) (μ.bind K') := by
  intro y
  rw [PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum fun a => by rw [mul_left_comm]; exact mul_le_mul' le_rfl (h a y)

theorem dom_trans {X : Type} {c d : ℝ≥0∞} {μ ν ρ : PMF X} (h : Dom c μ ν) (h' : Dom d ν ρ) :
    Dom (c * d) μ ρ := fun a =>
  (h a).trans (by rw [mul_assoc]; exact mul_le_mul' le_rfl (h' a))

theorem dom_bind {X Y : Type} {c d : ℝ≥0∞} {μ ν : PMF X} {K K' : X → PMF Y} (h : Dom c μ ν)
    (h' : ∀ a, Dom d (K a) (K' a)) : Dom (c * d) (μ.bind K) (ν.bind K') :=
  dom_trans (dom_bind_left h K) (dom_bind_right ν h')

theorem dom_map {X Y : Type} {c : ℝ≥0∞} {μ ν : PMF X} (h : Dom c μ ν) (f : X → Y) :
    Dom c (μ.map f) (ν.map f) := by
  rw [← PMF.bind_pure_comp, ← PMF.bind_pure_comp]
  exact dom_bind_left h _

theorem dom_outer {X : Type} {c : ℝ≥0∞} {μ ν : PMF X} (h : Dom c μ ν) (E : Set X) :
    μ.toOuterMeasure E ≤ c * ν.toOuterMeasure E := by
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun a => ?_
  by_cases ha : a ∈ E
  · simp only [Set.indicator_of_mem ha]; exact h a
  · simp [Set.indicator_of_notMem ha]

theorem dom_pairL {c : ℝ≥0∞} {D U : PMF ℕ} (h : Dom c D U) : Dom (c ^ 2) (pairL D) (pairL U) := by
  have := dom_bind h fun a => dom_bind h fun b => dom_refl (PMF.pure (a, b))
  unfold pairL
  simpa [pow_two] using this

theorem dom_quadL {c : ℝ≥0∞} {D U : PMF ℕ} (h : Dom c D U) : Dom (c ^ 4) (quadL D) (quadL U) := by
  have := dom_bind h fun a => dom_bind h fun b => dom_bind h fun c' => dom_bind h fun d =>
    dom_refl (PMF.pure (a, b, c', d))
  unfold quadL
  have e : c * (c * (c * (c * 1))) = c ^ 4 := by ring
  rwa [e] at this

theorem dom_restOf {c : ℝ≥0∞} {P2 P2' : PMF (ℕ × ℕ)} {Q4 Q4' : PMF (ℕ × ℕ × ℕ × ℕ)} {d : ℝ≥0∞}
    (h2 : Dom c P2 P2') (h4 : Dom d Q4 Q4') : Dom (c * d) (restOf C P2 Q4) (restOf C P2' Q4') := by
  have := dom_bind_right (uniformWord C.pH.keyLen) fun s =>
    dom_bind (K := fun st => Q4.map (mk s st.1 st.2)) (K' := fun st => Q4'.map (mk s st.1 st.2))
      h2 fun st => dom_map h4 (mk s st.1 st.2)
  exact this

theorem dom_gameR {c : ℝ≥0∞} (b : Bool) (A : Machine 2) (Dα Dβ : PMF ℕ) (Γ : ℕ → ℕ → PMF ℕ)
    {RL RL' : PMF Rest} (h : Dom c RL RL') (kz : Rest → ℕ → ℕ → PMF (List Bool))
    (dq : ℕ → Rest → ℕ → ℕ → List Bool → PMF (List Bool))
    (bad : ℕ → Rest → ℕ → ℕ → List Bool → Prop) :
    Dom c (gameR C b A Dα Dβ Γ RL kz dq bad) (gameR C b A Dα Dβ Γ RL' kz dq bad) :=
  dom_bind_right _ fun _ => dom_bind_right _ fun _ => dom_bind_right _ fun _ =>
    dom_bind_left h _

/-! ### The view depends on the public key and `z'` only -/

/-- On `L_u`, the real decryption depends on the key only through `s` and the exponents of
`h, h₁, h₂`. -/
theorem csDec_congr_onL (α : ℕ) {R R' : Rest} (hs : R.s = R'.s) (h0 : hE C α R = hE C α R')
    (h1 : h1E C α R = h1E C α R') (h2 : h2E C α R = h2E C α R') (ĉ : List Bool)
    (hL : ¬ OffL C α ĉ) : csDec C R ĉ = csDec C R' ĉ := by
  unfold csDec
  split
  · rename_i v w z' c hd
    split_ifs with hG
    · have hw : dlogOf C w = α * dlogOf C v % C.P.q := by
        by_contra hne; exact hL ⟨v, w, z', c, hd, hG.1, hG.2, hne⟩
      unfold decCore
      rw [hw, ← h12E_mul C α R (dlogOf C v) (rhoOf C R.s v w),
        ← h12E_mul C α R' (dlogOf C v) (rhoOf C R'.s v w), ← hE_mul C α R (dlogOf C v),
        ← hE_mul C α R' (dlogOf C v), h0, h1, h2, hs]
    · rfl
  · rfl

theorem coll_congr {R R' : Rest} (hs : R.s = R'.s) (β γ : ℕ) (ĉ : List Bool) :
    Coll C R β γ ĉ ↔ Coll C R' β γ ĉ := by
  unfold Coll; rw [hs]

/-- The rule of Games 5–7 depends on the key only through `s` and the exponents of `h, h₁, h₂`. -/
theorem dqL_congr (α : ℕ) {R R' : Rest} (hs : R.s = R'.s) (h0 : hE C α R = hE C α R')
    (h1 : h1E C α R = h1E C α R') (h2 : h2E C α R = h2E C α R') (β γ : ℕ) :
    dqL C α R β γ = dqL C α R' β γ := by
  funext ĉ
  unfold dqL
  have hc := coll_congr C hs β γ ĉ
  by_cases ho : OffL C α ĉ
  · simp [ho]
  · by_cases hc' : Coll C R β γ ĉ
    · simp [ho, hc', hc.mp hc']
    · rw [if_neg (by tauto), if_neg (by tauto)]
      exact csDec_congr_onL C α hs h0 h1 h2 ĉ ho

theorem pkWord_congr (α : ℕ) {R R' : Rest} (hs : R.s = R'.s) (h0 : hE C α R = hE C α R')
    (h1 : h1E C α R = h1E C α R') (h2 : h2E C α R = h2E C α R') :
    pkWord C α R = pkWord C α R' := by
  unfold pkWord; rw [hs, h0, h1, h2]

/-- **The run of Games 5–7 depends on the key only through the public key and `z'`.** -/
theorem run_congr (b : Bool) (A : Machine 2) (α : ℕ) {R R' : Rest} (β γ : ℕ) (k : List Bool)
    (hs : R.s = R'.s) (h0 : hE C α R = hE C α R') (h1 : h1E C α R = h1E C α R')
    (h2 : h2E C α R = h2E C α R') (hz : zpOf C R β γ = zpOf C R' β γ)
    (bad : List Bool → Prop) :
    run C b A α R β γ k (dqL C α R β γ) bad = run C b A α R' β γ k (dqL C α R' β γ) bad := by
  unfold run
  rw [pkWord_congr C α hs h0 h1 h2, hz, dqL_congr C α hs h0 h1 h2]

/-! ### The flag only records -/

open Classical in
/-- Whether a query raises the flag of `hybO` from the list `L` of answered challenges. -/
noncomputable def flagOf (v w z' : List Bool) (bad : List Bool → Prop) (q : Fin 2 × List Bool)
    (L : List (List Bool)) : Bool :=
  decide (q.1 ≠ PKE.encOp ∧ q.2 ∉ L) && raises v w z' bad q.2

theorem hybO_flag_form (b : Bool) (v w z' k : List Bool) (dq : List Bool → PMF (List Bool))
    (bad : List Bool → Prop) (q : Fin 2 × List Bool) (L : List (List Bool)) (f : Bool) :
    hybO C b v w z' k dq bad q (L, f) =
      ((hybO C b v w z' k dq (fun _ => False) q (L, false)).map proj).map
        fun y => (y.1, (y.2, f || flagOf v w z' bad q L)) := by
  unfold hybO flagOf
  by_cases h0 : q.1 = PKE.encOp
  · simp only [h0, if_true]
    by_cases h1 : L ≠ []
    · simp [h1, proj]
    · simp only [h1, if_false]
      rcases encAns C b v w z' k q.2 with _ | μ
      · simp [proj]
      · simp [PMF.map_comp, proj, Function.comp_def]
  · simp only [h0, if_false]
    by_cases h1 : q.2 ∈ L
    · simp [h1, proj]
    · simp [h1, h0, PMF.map_comp, proj, Function.comp_def, raises]

end CramerShoup

end Foundations
