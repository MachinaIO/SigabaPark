import Definitions.Def_Foundations_CramerShoup_RejectAlg

/-!
# The Cramer–Shoup scheme `E_CS`: (12.27), rejection of invalid ciphertexts in Game 5

Boneh–Shoup (v0.6), proof of Theorem 12.9, (12.27) (p. 492), from Lemma 12.8 (universal₂
projective hashing, p. 488): in Game 5 (rules `dqL`), the probability that some decryption query
off `L_u` without a collision passes the check `ẑ' = f'(v̂, ŵ, ρ̂)` (the flag `badL`, the event
`Z₅`) is at most `c⁴ · T / q` (`rejectBound_holds`, which is `RejectBound C`).

**Proof.**

1. *Uniform key quadruple* (`dom_quadL`, `dom_gameR`): the four exponents `σ₁, τ₁, σ₂, τ₂ ← D`
   have a law at most `c⁴` times that of four uniform exponents; every probability is at most `c⁴`
   times the one with uniform exponents.
2. *Fixing the rest*: average over `α, β, γ` (`γ ≠ αβ`), `s`, `σ, τ` and the key `k` (which reads
   `σ, τ` only).
3. *Fibres of the view* (`fiber_le`): split the uniform quadruple `x` according to
   `φ(x) = (log h₁, log h₂, log z')`. On a fibre the run answers every query alike (`run_congr`,
   `dqL_congr`: the rules `dqL` reject every query off `L_u`, and on `L_u` decryption reads the
   public key only) and only the flag depends on `x` (`hybO_flag_form`). By `quad_inj`, for a
   given query at most one `x` of the fibre raises the flag. The flag union bound
   (`CSKit.flag_sum_le`, with the clock bounding the queries,
   `Turing.MultiTapePTM.query_bounds_runOracle`) bounds the fibre's contribution by
   `T · q⁻⁴`, and there are `q³` fibres: `T / q`.
-/

namespace Foundations

open SigabaNeo Cslib DLog NumberKit
open scoped ENNReal

namespace CramerShoup

variable (C : Comp)

/-- The fibre of the view: the exponents of `h₁`, `h₂` and `z'`. -/
noncomputable def phi (α β γ : ℕ) (s : List Bool) (σ τ : ℕ) (x : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (h1E C α (mk s σ τ x), h2E C α (mk s σ τ x),
    fpE C (mk s σ τ x) β γ (rhoOf C s (C.P.elt β) (C.P.elt γ)))

/-- `Z_q³`. -/
def cube : Finset (ℕ × ℕ × ℕ) :=
  Finset.range C.P.q ×ˢ (Finset.range C.P.q ×ˢ Finset.range C.P.q)

theorem phi_mem (hq : 0 < C.P.q) (α β γ : ℕ) (s : List Bool) (σ τ : ℕ) (x : ℕ × ℕ × ℕ × ℕ) :
    phi C α β γ s σ τ x ∈ cube C := by
  simp only [cube, phi, h1E, h2E, fpE, Finset.mem_product, Finset.mem_range]
  exact ⟨Nat.mod_lt _ hq, Nat.mod_lt _ hq, Nat.mod_lt _ hq⟩

/-- The weight bound of a fibre. -/
noncomputable def delta (v : ℕ × ℕ × ℕ) : ℝ≥0∞ := if v ∈ cube C then (C.P.q : ℝ≥0∞)⁻¹ ^ 4 else 0

theorem inv_pow_four (Q : ℝ≥0∞) (h0 : Q ≠ 0) (ht : Q ≠ ⊤) : Q * (Q * Q) * Q⁻¹ ^ 4 = Q⁻¹ := by
  have e : Q * Q⁻¹ = 1 := ENNReal.mul_inv_cancel h0 ht
  calc Q * (Q * Q) * Q⁻¹ ^ 4 = (Q * Q⁻¹) * ((Q * Q⁻¹) * ((Q * Q⁻¹) * Q⁻¹)) := by ring
    _ = Q⁻¹ := by rw [e]; ring

theorem tsum_delta (hq : 1 ≤ C.P.q) : ∑' v, delta C v = (C.P.q : ℝ≥0∞)⁻¹ := by
  rw [tsum_eq_sum (s := cube C) fun v hv => by simp [delta, hv]]
  rw [Finset.sum_congr rfl (g := fun _ => (C.P.q : ℝ≥0∞)⁻¹ ^ 4) fun v hv => by
    simp only [delta, if_pos hv]]
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : ((cube C).card : ℝ≥0∞) = (C.P.q : ℝ≥0∞) * ((C.P.q : ℝ≥0∞) * (C.P.q : ℝ≥0∞)) := by
    simp [cube, Finset.card_product]
  rw [hcard]
  exact inv_pow_four _ (by exact_mod_cast (show C.P.q ≠ 0 by omega)) (ENNReal.natCast_ne_top _)

theorem zpOf_mk (α β γ : ℕ) (s : List Bool) (σ τ : ℕ) (x : ℕ × ℕ × ℕ × ℕ) :
    zpOf C (mk s σ τ x) β γ = C.P.elt (phi C α β γ s σ τ x).2.2 := rfl

/-- The flag of `badL` from a key quadruple. -/
noncomputable def badX (α β γ : ℕ) (s : List Bool) (σ τ : ℕ) (x : ℕ × ℕ × ℕ × ℕ)
    (q : Fin 2 × List Bool) (L : List (List Bool)) : Bool :=
  flagOf (C.P.elt β) (C.P.elt γ) (zpOf C (mk s σ τ x) β γ) (badL C α (mk s σ τ x) β γ) q L

/-- **At most one key quadruple of a fibre raises the flag on a given query** (Lemma 12.8). -/
theorem badX_unique (hv : C.P.Valid) (hdig : 2 ^ C.pH.digestLen ≤ C.P.q)
    (hWD : TCRHash.WellDefined C.pH C.hH)
    (hM : ∀ a b : ℕ, a < C.P.q → b < C.P.q →
      TCRHash.IsMsg C.pH (encodeTuple [C.P.elt a, C.P.elt b]))
    {α β γ : ℕ} (hβ : β < C.P.q) (hγ : γ < C.P.q) (hγne : γ ≠ α * β % C.P.q)
    {s : List Bool} (hs : s.length = C.pH.keyLen) (σ τ : ℕ) {x x' : ℕ × ℕ × ℕ × ℕ}
    (hx : x.1 < C.P.q ∧ x.2.1 < C.P.q ∧ x.2.2.1 < C.P.q ∧ x.2.2.2 < C.P.q)
    (hx' : x'.1 < C.P.q ∧ x'.2.1 < C.P.q ∧ x'.2.2.1 < C.P.q ∧ x'.2.2.2 < C.P.q)
    (hφ : phi C α β γ s σ τ x = phi C α β γ s σ τ x') (q : Fin 2 × List Bool)
    (L : List (List Bool)) (hb : badX C α β γ s σ τ x q L = true)
    (hb' : badX C α β γ s σ τ x' q L = true) : x = x' := by
  have hq0 : 0 < C.P.q := hv.2.1.pos
  simp only [badX, flagOf, raises, Bool.and_eq_true, decide_eq_true_eq] at hb hb'
  obtain ⟨-, hpre, hoff, hcoll, hpass⟩ := hb
  obtain ⟨-, -, -, -, hpass'⟩ := hb'
  obtain ⟨v₁, w₁, z₁, c, hd, hv₁, hw₁, hz⟩ := hpass
  obtain ⟨v₂, w₂, z₂, c₂, hd₂, -, -, hz₂⟩ := hpass'
  rw [hd] at hd₂
  simp only [Option.some.injEq, List.cons.injEq, and_true] at hd₂
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hd₂
  obtain ⟨v₃, w₃, z₃, c₃, hd₃, -, -, hne⟩ := hoff
  rw [hd] at hd₃
  simp only [Option.some.injEq, List.cons.injEq, and_true] at hd₃
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hd₃
  obtain ⟨b₀, hb₀, rfl⟩ := hw₁
  rw [dlogOf_elt C hv hb₀] at hne hz hz₂
  simp only [phi, Prod.mk.injEq] at hφ
  obtain ⟨e1, e2, e3⟩ := hφ
  by_cases hvw : (v₁, C.P.elt b₀) = (C.P.elt β, C.P.elt γ)
  · exfalso
    simp only [Prod.mk.injEq] at hvw
    obtain ⟨rfl, hbγ⟩ := hvw
    have hb₀γ : b₀ = γ := ElGamal.elt_injOn C.P hv hb₀ hγ hbγ
    subst hb₀γ
    rw [dlogOf_elt C hv hβ] at hz
    exact hpre ⟨c, by rw [hd, hz]; rfl⟩
  · have hdig' : dig C s (encodeTuple [v₁, C.P.elt b₀]) ≠
        dig C s (encodeTuple [C.P.elt β, C.P.elt γ]) := fun he =>
      hcoll ⟨v₁, C.P.elt b₀, z₁, c, hd, hv₁, InG_elt C hb₀, hvw, he⟩
    have hρ := rhoOf_ne C hdig hWD hM hs hv₁ (InG_elt C hb₀) (InG_elt C hβ) (InG_elt C hγ) hdig'
    have e4 : fpE C (mk s σ τ x) (dlogOf C v₁) b₀ (rhoOf C s v₁ (C.P.elt b₀)) =
        fpE C (mk s σ τ x') (dlogOf C v₁) b₀ (rhoOf C s v₁ (C.P.elt b₀)) :=
      ElGamal.elt_injOn C.P hv (Nat.mod_lt _ hq0) (Nat.mod_lt _ hq0) (hz.symm.trans hz₂)
    exact quad_inj C hv.2.1 s σ τ hγ hγne hb₀ hne (Nat.mod_lt _ hq0) (Nat.mod_lt _ hq0)
      (Ne.symm hρ) hx hx' e1 e2 e3 e4

/-- The run as an oracle run (`Machine.runWith`). -/
theorem run_eq_runWith (b : Bool) (A : Machine 2) (α : ℕ) (R : Rest) (β γ : ℕ) (k : List Bool)
    (dq : List Bool → PMF (List Bool)) (bad : List Bool → Prop) :
    run C b A α R β γ k dq bad = ProbOracleComp.runWith
      (hybO C b (C.P.elt β) (C.P.elt γ) (zpOf C R β γ) k dq bad)
      (A.machine.runOracle A.time (PKE.view C.p (pkWord C α R))) ([], false) := rfl

/-- **One fibre**: its contribution to the flag is at most `T · q⁻⁴`. -/
theorem fiber_le (hv : C.P.Valid) (hdig : 2 ^ C.pH.digestLen ≤ C.P.q)
    (hWD : TCRHash.WellDefined C.pH C.hH)
    (hM : ∀ a b : ℕ, a < C.P.q → b < C.P.q →
      TCRHash.IsMsg C.pH (encodeTuple [C.P.elt a, C.P.elt b]))
    (b : Bool) (A : Machine 2) {α β γ : ℕ} (hβ : β < C.P.q) (hγ : γ < C.P.q)
    (hγne : γ ≠ α * β % C.P.q) {s : List Bool} (hs : s.length = C.pH.keyLen) (σ τ : ℕ)
    (k : List Bool) (v : ℕ × ℕ × ℕ) :
    ∑' x, (quadL (uniformZ C.P.q) x * (if phi C α β γ s σ τ x = v then 1 else 0)) *
        (run C b A α (mk s σ τ x) β γ k (dqL C α (mk s σ τ x) β γ)
          (badL C α (mk s σ τ x) β γ)).toOuterMeasure flag ≤ A.time * delta C v := by
  have hq1 : 1 ≤ C.P.q := hv.2.1.one_lt.le
  set w : ℕ × ℕ × ℕ × ℕ → ℝ≥0∞ :=
    fun x => quadL (uniformZ C.P.q) x * (if phi C α β γ s σ τ x = v then 1 else 0) with hw
  have hw0 : ∀ x, w x ≠ 0 → quadL (uniformZ C.P.q) x ≠ 0 ∧ phi C α β γ s σ τ x = v := by
    intro x hx
    simp only [hw, ne_eq, mul_eq_zero, not_or, ite_eq_right_iff, Classical.not_imp] at hx
    exact ⟨hx.1, hx.2.1⟩
  show ∑' x, w x * _ ≤ _
  by_cases hex : ∃ x₀, w x₀ ≠ 0
  swap
  · push Not at hex
    simp only [hex, zero_mul, tsum_zero]
    exact zero_le
  obtain ⟨x₀, h₀⟩ := hex
  obtain ⟨-, hφ₀⟩ := hw0 x₀ h₀
  let R₀ := mk s σ τ x₀
  let O : ℕ × ℕ × ℕ × ℕ → Fin 2 × List Bool → StateT (List (List Bool) × Bool) PMF (List Bool) :=
    fun x => hybO C b (C.P.elt β) (C.P.elt γ) (zpOf C (mk s σ τ x) β γ) k
      (dqL C α (mk s σ τ x) β γ) (badL C α (mk s σ τ x) β γ)
  let Ao : Fin 2 × List Bool → StateT (List (List Bool)) PMF (List Bool) := fun q L =>
    (hybO C b (C.P.elt β) (C.P.elt γ) (zpOf C R₀ β γ) k (dqL C α R₀ β γ) (fun _ => False) q
      (L, false)).map proj
  let prog := A.machine.runOracle A.time (PKE.view C.p (pkWord C α R₀))
  have hfib : ∀ x, w x ≠ 0 → h1E C α (mk s σ τ x) = h1E C α R₀ ∧
      h2E C α (mk s σ τ x) = h2E C α R₀ ∧ zpOf C (mk s σ τ x) β γ = zpOf C R₀ β γ := by
    intro x hx
    obtain ⟨-, hφ⟩ := hw0 x hx
    have e := hφ.trans hφ₀.symm
    simp only [phi, Prod.mk.injEq] at e
    refine ⟨e.1, e.2.1, ?_⟩
    rw [zpOf_mk C α, zpOf_mk C α]
    simp only [phi, e.2.2]
  have hO : ∀ x, w x ≠ 0 → ∀ q L f, O x q (L, f) =
      (Ao q L).map fun y => (y.1, (y.2, f || badX C α β γ s σ τ x q L)) := by
    intro x hx q L f
    obtain ⟨h1, h2, hz⟩ := hfib x hx
    simp only [O, Ao, badX]
    rw [hybO_flag_form, hz, dqL_congr C α (R := mk s σ τ x) (R' := R₀) rfl rfl h1 h2]
  have hP : ∀ x, w x * (run C b A α (mk s σ τ x) β γ k (dqL C α (mk s σ τ x) β γ)
      (badL C α (mk s σ τ x) β γ)).toOuterMeasure flag =
      w x * (ProbOracleComp.runWith (O x) prog ([], (fun _ => false) x)).toOuterMeasure
        CSKit.flagged := by
    intro x
    by_cases hx : w x = 0
    · rw [hx, zero_mul, zero_mul]
    · obtain ⟨h1, h2, -⟩ := hfib x hx
      rw [run_eq_runWith, pkWord_congr C α (R := mk s σ τ x) (R' := R₀) rfl rfl h1 h2]
      rfl
  have hδ : ∀ q L, ∑' x, w x * (if badX C α β γ s σ τ x q L then 1 else 0) ≤ delta C v := by
    intro q L
    refine tsum_le_of_subsingleton _ _ (fun x => ?_) (fun x x' hx hx' => ?_)
    · by_cases hx : w x = 0
      · rw [hx, zero_mul]; exact zero_le
      · obtain ⟨-, hφ⟩ := hw0 x hx
        have hmem : v ∈ cube C := hφ ▸ phi_mem C (by omega) α β γ s σ τ x
        calc w x * _ ≤ w x := mul_le_of_le_one_right' (by split_ifs <;> simp)
          _ ≤ quadL (uniformZ C.P.q) x := by
              show quadL (uniformZ C.P.q) x * _ ≤ _
              exact mul_le_of_le_one_right' (by split_ifs <;> simp)
          _ ≤ (C.P.q : ℝ≥0∞)⁻¹ ^ 4 := quadL_le hq1 x
          _ = delta C v := by rw [delta, if_pos hmem]
    · have hwx : w x ≠ 0 := left_ne_zero_of_mul hx
      have hwx' : w x' ≠ 0 := left_ne_zero_of_mul hx'
      have hbx : badX C α β γ s σ τ x q L = true := by
        by_contra h; simp [h] at hx
      have hbx' : badX C α β γ s σ τ x' q L = true := by
        by_contra h; simp [h] at hx'
      obtain ⟨hq, hφ⟩ := hw0 x hwx
      obtain ⟨hq', hφ'⟩ := hw0 x' hwx'
      exact badX_unique C hv hdig hWD hM hβ hγ hγne hs σ τ (quadL_lt hq1 hq) (quadL_lt hq1 hq')
        (hφ.trans hφ'.symm) q L hbx hbx'
  have hb := (Turing.MultiTapePTM.query_bounds_runOracle A.machine A.time
    (PKE.view C.p (pkWord C α R₀))).1
  have hb' : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (fun _ => 1)) prog A.time :=
    hb.of_le fun q => by rcases q with _ | _ <;> simp
  rw [tsum_congr hP]
  have := CSKit.flag_sum_le w Ao (badX C α β γ s σ τ) O hO (delta C v) hδ hb' [] (fun _ => false)
  simpa using this

/-- **The core of (12.27)**: with uniform key quadruple, the flag has probability at most
`T / q`. -/
theorem core_flag (hv : C.P.Valid) (hdig : 2 ^ C.pH.digestLen ≤ C.P.q)
    (hWD : TCRHash.WellDefined C.pH C.hH)
    (hM : ∀ a b : ℕ, a < C.P.q → b < C.P.q →
      TCRHash.IsMsg C.pH (encodeTuple [C.P.elt a, C.P.elt b]))
    (b : Bool) (A : Machine 2) {α β γ : ℕ} (hβ : β < C.P.q) (hγ : γ < C.P.q)
    (hγne : γ ≠ α * β % C.P.q) {s : List Bool} (hs : s.length = C.pH.keyLen) (σ τ : ℕ)
    (k : List Bool) :
    ((quadL (uniformZ C.P.q)).bind fun x => run C b A α (mk s σ τ x) β γ k
      (dqL C α (mk s σ τ x) β γ) (badL C α (mk s σ τ x) β γ)).toOuterMeasure flag ≤
      A.time * (C.P.q : ℝ≥0∞)⁻¹ := by
  have hq1 : 1 ≤ C.P.q := hv.2.1.one_lt.le
  rw [PMF.toOuterMeasure_bind_apply]
  have hfib : ∀ (P : ℕ × ℕ × ℕ × ℕ → ℝ≥0∞), ∑' x, quadL (uniformZ C.P.q) x * P x =
      ∑' v, ∑' x, (quadL (uniformZ C.P.q) x *
        (if phi C α β γ s σ τ x = v then 1 else 0)) * P x := by
    intro P
    rw [ENNReal.tsum_comm]
    refine tsum_congr fun x => ?_
    rw [tsum_eq_single (phi C α β γ s σ τ x) fun v hv => by simp [Ne.symm hv]]
    simp
  rw [hfib]
  calc _ ≤ ∑' v, (A.time : ℝ≥0∞) * delta C v :=
        ENNReal.tsum_le_tsum fun v => fiber_le C hv hdig hWD hM b A hβ hγ hγne hs σ τ k v
    _ = A.time * (C.P.q : ℝ≥0∞)⁻¹ := by rw [ENNReal.tsum_mul_left, tsum_delta C hq1]

/-! ### Averaging and supports -/

theorem outer_bind_le_const {X Y : Type} (μ : PMF X) (K : X → PMF Y) (E : Set Y) (ε : ℝ≥0∞)
    (h : ∀ a ∈ μ.support, (K a).toOuterMeasure E ≤ ε) : (μ.bind K).toOuterMeasure E ≤ ε := by
  rw [PMF.toOuterMeasure_bind_apply]
  calc ∑' a, μ a * (K a).toOuterMeasure E ≤ ∑' a, μ a * ε := ENNReal.tsum_le_tsum fun a => by
        by_cases ha : a ∈ μ.support
        · exact mul_le_mul' le_rfl (h a ha)
        · rw [(PMF.apply_eq_zero_iff μ a).mpr ha, zero_mul, zero_mul]
    _ = ε := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

theorem uniformNe_support {q x γ : ℕ} (hq : 2 ≤ q) (hx : x < q) (h : γ ∈ (uniformNe q x).support) :
    γ < q ∧ γ ≠ x := by
  have hne : ((Finset.range q).erase x).Nonempty := by
    by_cases hx0 : x = 0
    · exact ⟨1, Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩⟩
    · exact ⟨0, Finset.mem_erase.mpr ⟨Ne.symm hx0, Finset.mem_range.mpr (by omega)⟩⟩
  unfold uniformNe at h
  rw [dif_pos hne, Cslib.Probability.PMF.mem_support_uniformOfFinset_iff] at h
  exact ⟨Finset.mem_range.mp (Finset.mem_of_mem_erase h), Finset.ne_of_mem_erase h⟩

/-- **(12.27)**: in Game 5 the flag `badL` (the event `Z₅`) has probability at most
`c⁴ · T / q`. -/
theorem rejectBound_holds (hv : C.P.Valid) (hdig : 2 ^ C.pH.digestLen ≤ C.P.q)
    (hWD : TCRHash.WellDefined C.pH C.hH)
    (hM : ∀ a b : ℕ, a < C.P.q → b < C.P.q →
      TCRHash.IsMsg C.pH (encodeTuple [C.P.elt a, C.P.elt b])) : RejectBound C := by
  intro D c hc hDc b A
  have hq2 : 2 ≤ C.P.q := hv.2.1.two_le
  have hq1 : 1 ≤ C.P.q := by omega
  unfold pr
  rw [game_eq_gameR]
  have hdom : Dom (ENNReal.ofReal c ^ 4) (restOf C (pairL D) (quadL D))
      (restOf C (pairL D) (quadL (uniformZ C.P.q))) := by
    have := dom_restOf C (dom_refl (pairL D)) (dom_quadL (c := ENNReal.ofReal c) hDc)
    rwa [one_mul] at this
  have h1 := dom_outer (dom_gameR C b A (uniformZ C.P.q) (uniformZ C.P.q) (gNe C) hdom (kReal C)
    (dqL C) (badL C)) flag
  have h2 : (gameR C b A (uniformZ C.P.q) (uniformZ C.P.q) (gNe C)
      (restOf C (pairL D) (quadL (uniformZ C.P.q))) (kReal C) (dqL C) (badL C)).toOuterMeasure
      flag ≤ A.time * (C.P.q : ℝ≥0∞)⁻¹ := by
    unfold gameR
    refine outer_bind_le_const _ _ _ _ fun α _ => ?_
    refine outer_bind_le_const _ _ _ _ fun β hβ => ?_
    refine outer_bind_le_const _ _ _ _ fun γ hγ => ?_
    have hβq : β < C.P.q := uniformZ_lt hq1 ((PMF.mem_support_iff _ _).mp hβ)
    obtain ⟨hγq, hγne⟩ := uniformNe_support hq2 (Nat.mod_lt _ (by omega)) hγ
    unfold restOf
    rw [PMF.bind_bind]
    refine outer_bind_le_const _ _ _ _ fun s hs => ?_
    have hsl : s.length = C.pH.keyLen := BitString.length_of_mem_support_uniformList hs
    rw [PMF.bind_bind]
    refine outer_bind_le_const _ _ _ _ fun st _ => ?_
    rw [PMF.bind_map]
    have e : ((quadL (uniformZ C.P.q)).bind ((fun R => (kReal C R β γ).bind fun k =>
        run C b A α R β γ k (dqL C α R β γ) (badL C α R β γ)) ∘ mk s st.1 st.2)) =
        (kReal C (mk s st.1 st.2 (0, 0, 0, 0)) β γ).bind fun k =>
          (quadL (uniformZ C.P.q)).bind fun x => run C b A α (mk s st.1 st.2 x) β γ k
            (dqL C α (mk s st.1 st.2 x) β γ) (badL C α (mk s st.1 st.2 x) β γ) := by
      rw [PMF.bind_comm]; rfl
    rw [e]
    refine outer_bind_le_const _ _ _ _ fun k _ => ?_
    exact core_flag C hv hdig hWD hM b A hβq hγq hγne hsl st.1 st.2 k
  have h3 := h1.trans (mul_le_mul' le_rfl h2)
  have hfin : ENNReal.ofReal c ^ 4 * ((A.time : ℝ≥0∞) * (C.P.q : ℝ≥0∞)⁻¹) ≠ ⊤ := by
    refine ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.inv_ne_top.mpr ?_))
    exact_mod_cast (show C.P.q ≠ 0 by omega)
  have h4 := ENNReal.toReal_mono hfin h3
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by linarith),
    ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast] at h4
  calc _ ≤ c ^ 4 * ((A.time : ℝ) * (C.P.q : ℝ)⁻¹) := h4
    _ = c ^ 4 * A.time / C.P.q := by rw [div_eq_mul_inv, mul_assoc]

end CramerShoup

end Foundations
