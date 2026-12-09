import Definitions.Def_Foundations_CramerShoup_Reject

/-!
# The Cramer–Shoup scheme `E_CS`: (12.28), the hidden key of Games 5 and 6

Boneh–Shoup (v0.6), proof of Theorem 12.9, (12.28) (p. 493), from Lemma 12.6 (universal
projective hashing, p. 486): replacing `k ← H(v, f(v, w))` by `k ← H(v, g^δ)`, `δ ←R Z_q`
(Game 5 → Game 6) moves `Pr[b̂ = 1]` by at most `2 (c² − 1)` (`hideClose_holds`, which is
`HideClose C`).

**Proof.**

1. *Uniform `σ, τ`* (`dom_pairL`, `ElGamal.close_of_le`): replacing `σ, τ ← D` by uniform
   exponents moves each game by at most `c² − 1`.
2. *Equal games for uniform `σ, τ`* (`hide_core`): with the rules `dqL` the run depends on
   `(σ, τ)` only through `log_g h = σ + α τ` (`run_congr`), and the key of Game 5 through
   `log_g f(v, w) = β σ + γ τ`. For `γ ≠ αβ` the map
   `Φ(σ, τ) = (σ + α τ, β σ + γ τ)` is a bijection of `Z_q²` (`sum_Phi`: determinant `γ − αβ`), so
   `(log h, log f(v, w))` is uniform on `Z_q²`: the hidden exponent is uniform and independent of
   the public key, exactly as `δ` of Game 6.
-/

namespace Foundations

open SigabaNeo Cslib DLog NumberKit
open scoped ENNReal

namespace CramerShoup

variable (C : Comp)

/-- `Φ(σ, τ) = (σ + α τ, β σ + γ τ)` on `Z_q²`. -/
def Phi (α β γ : ℕ) (st : ℕ × ℕ) : ℕ × ℕ :=
  ((st.1 + α * st.2) % C.P.q, (β * st.1 + γ * st.2) % C.P.q)

/-- `Z_q²`. -/
def square : Finset (ℕ × ℕ) := Finset.range C.P.q ×ˢ Finset.range C.P.q

theorem Phi_injOn (hq : C.P.q.Prime) {α β γ : ℕ} (hγ : γ < C.P.q) (hγne : γ ≠ α * β % C.P.q) :
    Set.InjOn (Phi C α β γ) (square C : Set (ℕ × ℕ)) := by
  haveI := Fact.mk hq
  rintro ⟨x1, x2⟩ hx ⟨y1, y2⟩ hy he
  simp only [square, Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
  simp only [Phi, Prod.mk.injEq] at he
  have f1 := cast_eq_of_mod he.1
  have f2 := cast_eq_of_mod he.2
  push_cast at f1 f2
  have gγ : (γ : ZMod C.P.q) - α * β ≠ 0 := sub_ne_zero.mpr (by
    have := cast_ne_of_ne hγ hγne; push_cast at this; exact this)
  have k : ((γ : ZMod C.P.q) - α * β) * (x2 - y2) = 0 := by
    linear_combination f2 - (β : ZMod C.P.q) * f1
  have d2 : (x2 : ZMod C.P.q) = y2 := sub_eq_zero.mp ((mul_eq_zero.mp k).resolve_left gγ)
  have d1 : (x1 : ZMod C.P.q) = y1 := by linear_combination f1 - (α : ZMod C.P.q) * d2
  rw [eq_of_cast hx.1 hy.1 d1, eq_of_cast hx.2 hy.2 d2]

/-- **`Φ` is a bijection of `Z_q²`** (for `γ ≠ αβ`): summing over `Φ(σ, τ)` is summing over
`Z_q²`. -/
theorem sum_Phi (hq : C.P.q.Prime) {α β γ : ℕ} (hγ : γ < C.P.q) (hγne : γ ≠ α * β % C.P.q)
    (g : ℕ × ℕ → ℝ≥0∞) :
    ∑ st ∈ square C, g (Phi C α β γ st) = ∑ p ∈ square C, g p := by
  have hinj := Phi_injOn C hq hγ hγne
  have himg : (square C).image (Phi C α β γ) = square C := by
    refine Finset.eq_of_subset_of_card_le (fun p hp => ?_) ?_
    · obtain ⟨st, -, rfl⟩ := Finset.mem_image.mp hp
      simp only [square, Phi, Finset.mem_product, Finset.mem_range]
      exact ⟨Nat.mod_lt _ hq.pos, Nat.mod_lt _ hq.pos⟩
    · rw [Finset.card_image_of_injOn hinj]
  rw [← Finset.sum_image hinj, himg]

theorem pairL_apply (D : PMF ℕ) (st : ℕ × ℕ) : pairL D st = D st.1 * D st.2 := by
  obtain ⟨a, b⟩ := st
  unfold pairL
  simp only [PMF.bind_apply, PMF.pure_apply]
  rw [tsum_eq_single a fun a' ha => by simp [Ne.symm ha]]
  rw [tsum_eq_single b fun b' hb => by simp [Ne.symm hb]]
  simp

theorem tsum_pairL (hq : 1 ≤ C.P.q) (f : ℕ × ℕ → ℝ≥0∞) :
    ∑' st, pairL (uniformZ C.P.q) st * f st =
      ∑ st ∈ square C, (C.P.q : ℝ≥0∞)⁻¹ * (C.P.q : ℝ≥0∞)⁻¹ * f st := by
  rw [tsum_eq_sum (s := square C) fun st hst => by
    simp only [square, Finset.mem_product, Finset.mem_range, not_and_or] at hst
    rw [pairL_apply, uniformZ_apply hq, uniformZ_apply hq]
    rcases hst with h | h <;> simp [h]]
  refine Finset.sum_congr rfl fun st hst => ?_
  simp only [square, Finset.mem_product, Finset.mem_range] at hst
  rw [pairL_apply, uniformZ_apply hq, uniformZ_apply hq, if_pos hst.1, if_pos hst.2]

theorem tsum_uniformZ (hq : 1 ≤ C.P.q) (f : ℕ → ℝ≥0∞) :
    ∑' a, uniformZ C.P.q a * f a = ∑ a ∈ Finset.range C.P.q, (C.P.q : ℝ≥0∞)⁻¹ * f a := by
  rw [tsum_eq_sum (s := Finset.range C.P.q) fun a ha => by
    rw [uniformZ_apply hq, if_neg (by simpa using ha), zero_mul]]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [uniformZ_apply hq, if_pos (Finset.mem_range.mp ha)]

/-- Averaging a function of the first coordinate over `Z_q²`. -/
theorem sum_square_fst (hq : 1 ≤ C.P.q) (K : ℕ → ℝ≥0∞) :
    ∑ p ∈ square C, (C.P.q : ℝ≥0∞)⁻¹ * (C.P.q : ℝ≥0∞)⁻¹ * K p.1 =
      ∑ h ∈ Finset.range C.P.q, (C.P.q : ℝ≥0∞)⁻¹ * K h := by
  rw [square, Finset.sum_product]
  refine Finset.sum_congr rfl fun h _ => ?_
  show ∑ y ∈ Finset.range C.P.q, (C.P.q : ℝ≥0∞)⁻¹ * (C.P.q : ℝ≥0∞)⁻¹ * K h = _
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc, ← mul_assoc,
    ENNReal.mul_inv_cancel (by exact_mod_cast (show C.P.q ≠ 0 by omega)) (ENNReal.natCast_ne_top _),
    one_mul]

theorem hE_mk_rep (α : ℕ) (s : List Bool) (σ τ : ℕ) (x : ℕ × ℕ × ℕ × ℕ) :
    hE C α (mk s ((σ + α * τ) % C.P.q) 0 x) = hE C α (mk s σ τ x) := by
  simp [hE, mk]

theorem h1E_mk (α : ℕ) (s : List Bool) (σ τ σ' τ' : ℕ) (x : ℕ × ℕ × ℕ × ℕ) :
    h1E C α (mk s σ τ x) = h1E C α (mk s σ' τ' x) := by simp [h1E, mk]

theorem h2E_mk (α : ℕ) (s : List Bool) (σ τ σ' τ' : ℕ) (x : ℕ × ℕ × ℕ × ℕ) :
    h2E C α (mk s σ τ x) = h2E C α (mk s σ' τ' x) := by simp [h2E, mk]

theorem zpOf_mk_eq (β γ : ℕ) (s : List Bool) (σ τ σ' τ' : ℕ) (x : ℕ × ℕ × ℕ × ℕ) :
    zpOf C (mk s σ τ x) β γ = zpOf C (mk s σ' τ' x) β γ := by simp [zpOf, fpE, mk]

theorem kReal_mk (β γ : ℕ) (s : List Bool) (st : ℕ × ℕ) (x : ℕ × ℕ × ℕ × ℕ) :
    kReal C (mk s st.1 st.2 x) β γ = KDF.eval C.pK C.h (C.P.elt β)
      (C.P.elt ((β * st.1 + γ * st.2) % C.P.q)) := by simp [kReal, fE, mk]

/-- **The core of (12.28)**: with uniform `σ, τ`, Games 5 and 6 have the same law. -/
theorem hide_core (hv : C.P.Valid) (b : Bool) (A : Machine 2) {α β γ : ℕ} (hγ : γ < C.P.q)
    (hγne : γ ≠ α * β % C.P.q) (s : List Bool) (x : ℕ × ℕ × ℕ × ℕ)
    (E : Set (List Bool × (List (List Bool) × Bool))) :
    ((pairL (uniformZ C.P.q)).bind fun st => (kReal C (mk s st.1 st.2 x) β γ).bind fun k =>
        run C b A α (mk s st.1 st.2 x) β γ k (dqL C α (mk s st.1 st.2 x) β γ)
          (fun _ => False)).toOuterMeasure E =
      ((pairL (uniformZ C.P.q)).bind fun st => (kHid C (mk s st.1 st.2 x) β γ).bind fun k =>
        run C b A α (mk s st.1 st.2 x) β γ k (dqL C α (mk s st.1 st.2 x) β γ)
          (fun _ => False)).toOuterMeasure E := by
  have hq1 : 1 ≤ C.P.q := hv.2.1.one_lt.le
  let H : ℕ → ℕ → ℝ≥0∞ := fun h e =>
    ((KDF.eval C.pK C.h (C.P.elt β) (C.P.elt e)).bind fun k =>
      run C b A α (mk s h 0 x) β γ k (dqL C α (mk s h 0 x) β γ) (fun _ => False)).toOuterMeasure E
  have hrun : ∀ (st : ℕ × ℕ) (k : List Bool),
      run C b A α (mk s st.1 st.2 x) β γ k (dqL C α (mk s st.1 st.2 x) β γ) (fun _ => False) =
        run C b A α (mk s ((st.1 + α * st.2) % C.P.q) 0 x) β γ k
          (dqL C α (mk s ((st.1 + α * st.2) % C.P.q) 0 x) β γ) (fun _ => False) := fun st k =>
    run_congr C b A α (R := mk s st.1 st.2 x) (R' := mk s ((st.1 + α * st.2) % C.P.q) 0 x)
      β γ k rfl (hE_mk_rep C α s st.1 st.2 x).symm (h1E_mk C α s _ _ _ _ x)
      (h2E_mk C α s _ _ _ _ x) (zpOf_mk_eq C β γ s _ _ _ _ x) _
  have hL : ∀ st : ℕ × ℕ, ((kReal C (mk s st.1 st.2 x) β γ).bind fun k =>
      run C b A α (mk s st.1 st.2 x) β γ k (dqL C α (mk s st.1 st.2 x) β γ)
        (fun _ => False)).toOuterMeasure E = H (Phi C α β γ st).1 (Phi C α β γ st).2 := by
    intro st
    simp only [H, Phi]
    rw [kReal_mk]
    simp only [hrun]
  have hR : ∀ st : ℕ × ℕ, ((kHid C (mk s st.1 st.2 x) β γ).bind fun k =>
      run C b A α (mk s st.1 st.2 x) β γ k (dqL C α (mk s st.1 st.2 x) β γ)
        (fun _ => False)).toOuterMeasure E =
      ∑ δ ∈ Finset.range C.P.q, (C.P.q : ℝ≥0∞)⁻¹ * H (Phi C α β γ st).1 δ := by
    intro st
    simp only [H, Phi, kHid]
    rw [PMF.bind_bind, PMF.toOuterMeasure_bind_apply, tsum_uniformZ C hq1]
    simp only [hrun]
  rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
  simp only [hL, hR]
  rw [tsum_pairL C hq1, tsum_pairL C hq1]
  rw [sum_Phi C hv.2.1 hγ hγne (fun p => (C.P.q : ℝ≥0∞)⁻¹ * (C.P.q : ℝ≥0∞)⁻¹ * H p.1 p.2)]
  rw [sum_Phi C hv.2.1 hγ hγne (fun p => (C.P.q : ℝ≥0∞)⁻¹ * (C.P.q : ℝ≥0∞)⁻¹ *
    ∑ δ ∈ Finset.range C.P.q, (C.P.q : ℝ≥0∞)⁻¹ * H p.1 δ)]
  rw [sum_square_fst C hq1 (fun h => ∑ δ ∈ Finset.range C.P.q, (C.P.q : ℝ≥0∞)⁻¹ * H h δ)]
  rw [square, Finset.sum_product]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  ring

theorem outer_bind_congr {X Y : Type} (μ : PMF X) (K K' : X → PMF Y) (E : Set Y)
    (h : ∀ a ∈ μ.support, (K a).toOuterMeasure E = (K' a).toOuterMeasure E) :
    (μ.bind K).toOuterMeasure E = (μ.bind K').toOuterMeasure E := by
  rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ μ.support
  · rw [h a ha]
  · rw [(PMF.apply_eq_zero_iff μ a).mpr ha, zero_mul, zero_mul]

/-- Games 5 and 6 with uniform `σ, τ` give every event the same probability. -/
theorem hide_games_eq (hv : C.P.Valid) (D : PMF ℕ) (b : Bool) (A : Machine 2)
    (E : Set (List Bool × (List (List Bool) × Bool))) :
    (gameR C b A (uniformZ C.P.q) (uniformZ C.P.q) (gNe C)
      (restOf C (pairL (uniformZ C.P.q)) (quadL D)) (kReal C) (dqL C) badNone).toOuterMeasure E =
    (gameR C b A (uniformZ C.P.q) (uniformZ C.P.q) (gNe C)
      (restOf C (pairL (uniformZ C.P.q)) (quadL D)) (kHid C) (dqL C) badNone).toOuterMeasure E := by
  have hq2 : 2 ≤ C.P.q := hv.2.1.two_le
  unfold gameR
  refine outer_bind_congr _ _ _ _ fun α _ => ?_
  refine outer_bind_congr _ _ _ _ fun β _ => ?_
  refine outer_bind_congr _ _ _ _ fun γ hγ => ?_
  obtain ⟨hγq, hγne⟩ := uniformNe_support hq2 (Nat.mod_lt _ (by omega)) hγ
  unfold restOf
  rw [PMF.bind_bind, PMF.bind_bind]
  refine outer_bind_congr _ _ _ _ fun s _ => ?_
  rw [PMF.bind_bind, PMF.bind_bind]
  simp only [PMF.bind_map]
  rw [PMF.bind_comm, PMF.bind_comm (pairL (uniformZ C.P.q))]
  refine outer_bind_congr _ _ _ _ fun x _ => ?_
  exact hide_core C hv b A hγq hγne s x E

/-- **(12.28)**: Games 5 and 6 are within `2 (c² − 1)`. -/
theorem hideClose_holds (hv : C.P.Valid) : HideClose C := by
  intro D c hc hDc b A
  have hc0 : 0 ≤ c := by linarith
  have hc2 : 1 ≤ c ^ 2 := by nlinarith
  have hdom : ∀ R, restOf C (pairL D) (quadL D) R ≤
      ENNReal.ofReal (c ^ 2) * restOf C (pairL (uniformZ C.P.q)) (quadL D) R := by
    intro R
    have := dom_restOf C (dom_pairL (c := ENNReal.ofReal c) hDc) (dom_refl (quadL D)) R
    rwa [mul_one, ← ENNReal.ofReal_pow hc0] at this
  have step : ∀ kz : Rest → ℕ → ℕ → PMF (List Bool),
      |pr (game C b A (uniformZ C.P.q) (uniformZ C.P.q) (gNe C) D kz (dqL C) badNone) win -
        pr (gameR C b A (uniformZ C.P.q) (uniformZ C.P.q) (gNe C)
          (restOf C (pairL (uniformZ C.P.q)) (quadL D)) kz (dqL C) badNone) win| ≤ c ^ 2 - 1 := by
    intro kz
    rw [game_eq_gameR]
    unfold pr gameR
    exact CSKit.abs_outer_bind_sub_le _ _ _ _ fun α _ =>
      CSKit.abs_outer_bind_sub_le _ _ _ _ fun β _ =>
        CSKit.abs_outer_bind_sub_le _ _ _ _ fun γ _ => ElGamal.close_of_le hc2 hdom _ _
  have s5 := step (kReal C)
  have s6 := step (kHid C)
  have e : pr (gameR C b A (uniformZ C.P.q) (uniformZ C.P.q) (gNe C)
      (restOf C (pairL (uniformZ C.P.q)) (quadL D)) (kReal C) (dqL C) badNone) win =
      pr (gameR C b A (uniformZ C.P.q) (uniformZ C.P.q) (gNe C)
      (restOf C (pairL (uniformZ C.P.q)) (quadL D)) (kHid C) (dqL C) badNone) win := by
    unfold pr; rw [hide_games_eq C hv D b A win]
  rw [e] at s5
  rw [abs_le] at s5 s6 ⊢
  constructor <;> linarith [s5.1, s5.2, s6.1, s6.2]

end CramerShoup

end Foundations
