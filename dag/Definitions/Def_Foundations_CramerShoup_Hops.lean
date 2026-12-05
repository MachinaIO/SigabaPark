import Definitions.Def_Foundations_Impl_CramerShoup

/-!
# The Cramer–Shoup scheme `E_CS`: the hops of the proof of Theorem 12.9

Boneh–Shoup (v0.6), proof of Theorem 12.9 (p. 489–493), on the games of
`Def_Foundations_Impl_CramerShoup` (fixed challenge bit `b`):

* `run_win_bad`: the flag does not change the adversary's output law (it only records events).
* `run_flag_hop`, `game_flag_hop`: **widening the rejection rule** (Games 3 → 4 → 5, with the
  Difference Lemma, `CSKit.until_bad_close`): rules that agree on the queries that do not raise
  the flag give probabilities of `b̂ = 1` within the probability of the flag.
* `dqReal_dqColl_agree`, `dqColl_dqL_agree`: the rules of Games 3/4 agree outside `Coll` (the flag
  of Game 4), the rules of Games 4/5 agree outside `badL` (the event `Z₅`).
* `game_swap_α`, `game_swap_β`, `game_swap_γ`: **sampler steps**: a sampler at most `c` times
  another moves every probability by at most `c − 1` (`ElGamal.close_of_le`).
* `game_gU_gNe`: **Games 2 → 3** (`γ ←R Z_q` versus `γ ←R Z_q \ {αβ}`): at most `1/q`
  (`CSKit.close_of_ge`, Exercise 10.7).
-/

namespace Foundations

open SigabaNeo Cslib DLog NumberKit
open scoped ENNReal

namespace CramerShoup

variable (C : Comp)

/-- Forget the flag. -/
def proj : List Bool × (List (List Bool) × Bool) → List Bool × List (List Bool) :=
  fun y => (y.1, y.2.1)

theorem hybO_proj (b : Bool) (v w z' k : List Bool) (dq : List Bool → PMF (List Bool))
    (bad bad' : List Bool → Prop) (q : Fin 2 × List Bool) (s : List (List Bool)) (f : Bool) :
    (hybO C b v w z' k dq bad q (s, f)).map proj =
      (hybO C b v w z' k dq bad' q (s, false)).map proj := by
  unfold hybO
  by_cases h0 : q.1 = PKE.encOp
  · simp only [h0, if_true]
    by_cases h1 : s ≠ []
    · simp [h1, proj]
    · simp only [h1, if_false]
      rcases encAns C b v w z' k q.2 with _ | μ
      · simp [proj]
      · simp [PMF.map_comp, proj, Function.comp_def]
  · simp only [h0, if_false]
    by_cases h1 : q.2 ∈ s
    · simp [h1, proj]
    · simp [h1, PMF.map_comp, proj, Function.comp_def]

/-- The flag does not change the law of the adversary's output. -/
theorem run_win_bad (b : Bool) (A : Machine 2) (α : ℕ) (R : Rest) (β γ : ℕ) (k : List Bool)
    (dq : List Bool → PMF (List Bool)) (bad bad' : List Bool → Prop) :
    pr (run C b A α R β γ k dq bad) win = pr (run C b A α R β γ k dq bad') win := by
  let O₀ : Fin 2 × List Bool → StateT (List (List Bool)) PMF (List Bool) := fun q s =>
    (hybO C b (C.P.elt β) (C.P.elt γ) (zpOf C R β γ) k dq bad q (s, false)).map proj
  have e1 := CSKit.runWith_forget O₀ (hybO C b (C.P.elt β) (C.P.elt γ) (zpOf C R β γ) k dq bad)
    (fun q s f => hybO_proj C b _ _ _ k dq bad bad q s f)
    (A.machine.runOracle A.time (PKE.view C.p (pkWord C α R))) [] false
  have e2 := CSKit.runWith_forget O₀ (hybO C b (C.P.elt β) (C.P.elt γ) (zpOf C R β γ) k dq bad')
    (fun q s f => hybO_proj C b _ _ _ k dq bad' bad q s f)
    (A.machine.runOracle A.time (PKE.view C.p (pkWord C α R))) [] false
  have key : ∀ μ : PMF (List Bool × (List (List Bool) × Bool)),
      pr μ win = pr (μ.map proj) win := by
    intro μ
    unfold pr
    rw [PMF.toOuterMeasure_map_apply]
    rfl
  rw [key, key (run C b A α R β γ k dq bad')]
  unfold run Machine.runWith
  exact congrArg (fun μ => pr μ win) (e1.trans e2.symm)

/-- The decryption answers of two rules agree on a query that does not raise the flag. -/
theorem decAns_congr (v w z' k : List Bool) (dq₁ dq₂ : List Bool → PMF (List Bool))
    (bad : List Bool → Prop) (hdq : ∀ ĉ, ¬ bad ĉ → dq₁ ĉ = dq₂ ĉ) (ĉ : List Bool)
    (hr : raises v w z' bad ĉ = false) :
    decAns C v w z' k dq₁ ĉ = decAns C v w z' k dq₂ ĉ := by
  unfold decAns
  unfold raises at hr
  by_cases hp : HasPre v w z' ĉ
  · simp only [hp, dif_pos]
  · simp only [hp, dif_neg, not_false_eq_true]
    refine hdq ĉ fun hb => ?_
    simp [hp, hb] at hr

theorem hybO_mono (b : Bool) (v w z' k : List Bool) (dq : List Bool → PMF (List Bool))
    (bad : List Bool → Prop) (q : Fin 2 × List Bool) (s : List (List Bool)) :
    ∀ y ∈ (hybO C b v w z' k dq bad q (s, true)).support, y.2.2 = true := by
  intro y hy
  unfold hybO at hy
  split_ifs at hy
  · simp at hy; rw [hy]
  · split at hy
    · rw [PMF.support_map] at hy; obtain ⟨c, -, rfl⟩ := hy; rfl
    · simp at hy; rw [hy]
  · simp at hy; rw [hy]
  · rw [PMF.support_map] at hy; obtain ⟨c, -, rfl⟩ := hy; simp

theorem hybO_agree (b : Bool) (v w z' k : List Bool) (dq₁ dq₂ : List Bool → PMF (List Bool))
    (bad : List Bool → Prop) (hdq : ∀ ĉ, ¬ bad ĉ → dq₁ ĉ = dq₂ ĉ) (q : Fin 2 × List Bool)
    (s : List (List Bool)) (y : List Bool × (List (List Bool) × Bool)) (hy : y.2.2 = false) :
    hybO C b v w z' k dq₁ bad q (s, false) y = hybO C b v w z' k dq₂ bad q (s, false) y := by
  unfold hybO
  split_ifs with h0 h1
  · rfl
  · rfl
  · rfl
  · simp only [Bool.false_or]
    rcases hr : raises v w z' bad q.2 with _ | _
    · rw [decAns_congr C v w z' k dq₁ dq₂ bad hdq q.2 hr]
    · rw [PMF.map_apply, PMF.map_apply]
      refine (ENNReal.tsum_eq_zero.mpr ?_).trans (ENNReal.tsum_eq_zero.mpr ?_).symm <;>
        intro x <;> rw [if_neg] <;> intro h <;> rw [h] at hy <;> simp at hy

/-- **Widening the rejection rule** (Difference Lemma): rules that agree on the queries that do
not raise the flag give probabilities of `b̂ = 1` within the probability of the flag. -/
theorem run_flag_hop (b : Bool) (A : Machine 2) (α : ℕ) (R : Rest) (β γ : ℕ) (k : List Bool)
    (dq₁ dq₂ : List Bool → PMF (List Bool)) (bad : List Bool → Prop)
    (hdq : ∀ ĉ, ¬ bad ĉ → dq₁ ĉ = dq₂ ĉ) :
    |pr (run C b A α R β γ k dq₁ bad) win - pr (run C b A α R β γ k dq₂ bad) win| ≤
      pr (run C b A α R β γ k dq₂ bad) flag :=
  CSKit.until_bad_close _ _ (hybO_mono C b _ _ _ k dq₁ bad) (hybO_mono C b _ _ _ k dq₂ bad)
    (hybO_agree C b _ _ _ k dq₁ dq₂ bad hdq) _ [] win

/-- The flag hop on whole games. -/
theorem game_flag_hop (b : Bool) (A : Machine 2) (Dα Dβ : PMF ℕ) (Γ : ℕ → ℕ → PMF ℕ) (D : PMF ℕ)
    (kz : Rest → ℕ → ℕ → PMF (List Bool))
    (dq₁ dq₂ : ℕ → Rest → ℕ → ℕ → List Bool → PMF (List Bool))
    (bad : ℕ → Rest → ℕ → ℕ → List Bool → Prop)
    (hdq : ∀ α R β γ ĉ, ¬ bad α R β γ ĉ → dq₁ α R β γ ĉ = dq₂ α R β γ ĉ) :
    |pr (game C b A Dα Dβ Γ D kz dq₁ bad) win - pr (game C b A Dα Dβ Γ D kz dq₂ bad) win| ≤
      pr (game C b A Dα Dβ Γ D kz dq₂ bad) flag := by
  unfold game pr
  rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply,
    PMF.toOuterMeasure_bind_apply]
  -- reduce to a pointwise bound averaged over all the draws
  have avg : ∀ {ι : Type} (μ : PMF ι) (f g h : ι → ℝ≥0∞), (∀ i, f i ≤ 1) → (∀ i, g i ≤ 1) →
      (∀ i ∈ μ.support, |(f i).toReal - (g i).toReal| ≤ (h i).toReal) → (∀ i, h i ≤ 1) →
      |(∑' i, μ i * f i).toReal - (∑' i, μ i * g i).toReal| ≤ (∑' i, μ i * h i).toReal := by
    intro ι μ f g h hf hg hfg hh
    have fin : ∀ u : ι → ℝ≥0∞, (∀ i, u i ≤ 1) → ∑' i, μ i * u i ≠ ⊤ := fun u hu =>
      ne_top_of_le_ne_top ENNReal.one_ne_top (le_trans (ENNReal.tsum_le_tsum fun i =>
        mul_le_of_le_one_right' (hu i)) (le_of_eq (PMF.tsum_coe μ)))
    have one : ∀ f g h : ι → ℝ≥0∞, (∀ i, f i ≤ 1) → (∀ i, g i ≤ 1) → (∀ i, h i ≤ 1) →
        (∀ i ∈ μ.support, (f i).toReal ≤ (g i).toReal + (h i).toReal) →
        (∑' i, μ i * f i).toReal ≤ (∑' i, μ i * g i).toReal + (∑' i, μ i * h i).toReal := by
      intro f g h hf hg hh hfg
      have hle : ∑' i, μ i * f i ≤ ∑' i, μ i * g i + ∑' i, μ i * h i := by
        rw [← ENNReal.tsum_add]
        refine ENNReal.tsum_le_tsum fun i => ?_
        rw [← mul_add]
        by_cases hi : i ∈ μ.support
        · refine mul_le_mul' le_rfl ?_
          have := hfg i hi
          rw [← ENNReal.toReal_add (ne_top_of_le_ne_top ENNReal.one_ne_top (hg i))
            (ne_top_of_le_ne_top ENNReal.one_ne_top (hh i))] at this
          exact (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (hf i))
            (ENNReal.add_ne_top.mpr ⟨ne_top_of_le_ne_top ENNReal.one_ne_top (hg i),
              ne_top_of_le_ne_top ENNReal.one_ne_top (hh i)⟩)).mp this
        · rw [(PMF.apply_eq_zero_iff μ i).mpr hi, zero_mul, zero_mul]
      have := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨fin g hg, fin h hh⟩) hle
      rwa [ENNReal.toReal_add (fin g hg) (fin h hh)] at this
    rw [abs_le]
    constructor
    · have := one g f h hg hf hh fun i hi => by have := hfg i hi; rw [abs_le] at this; linarith
      linarith
    · have := one f g h hf hg hh fun i hi => by have := hfg i hi; rw [abs_le] at this; linarith
      linarith
  have le1 : ∀ {β : Type} (μ : PMF β) (E : Set β), μ.toOuterMeasure E ≤ 1 :=
    fun μ E => ElGamal.outer_le_one μ E
  refine avg _ _ _ _ (fun _ => le1 _ _) (fun _ => le1 _ _) (fun α _ => ?_) (fun _ => le1 _ _)
  rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply,
    PMF.toOuterMeasure_bind_apply]
  refine avg _ _ _ _ (fun _ => le1 _ _) (fun _ => le1 _ _) (fun β _ => ?_) (fun _ => le1 _ _)
  rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply,
    PMF.toOuterMeasure_bind_apply]
  refine avg _ _ _ _ (fun _ => le1 _ _) (fun _ => le1 _ _) (fun γ _ => ?_) (fun _ => le1 _ _)
  rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply,
    PMF.toOuterMeasure_bind_apply]
  refine avg _ _ _ _ (fun _ => le1 _ _) (fun _ => le1 _ _) (fun R _ => ?_) (fun _ => le1 _ _)
  rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply,
    PMF.toOuterMeasure_bind_apply]
  refine avg _ _ _ _ (fun _ => le1 _ _) (fun _ => le1 _ _) (fun k _ => ?_) (fun _ => le1 _ _)
  exact run_flag_hop C b A α R β γ k _ _ _ (hdq α R β γ)

/-- The flag does not change the law of the adversary's output, on whole games. -/
theorem game_win_bad (b : Bool) (A : Machine 2) (Dα Dβ : PMF ℕ) (Γ : ℕ → ℕ → PMF ℕ) (D : PMF ℕ)
    (kz : Rest → ℕ → ℕ → PMF (List Bool)) (dq : ℕ → Rest → ℕ → ℕ → List Bool → PMF (List Bool))
    (bad bad' : ℕ → Rest → ℕ → ℕ → List Bool → Prop) :
    pr (game C b A Dα Dβ Γ D kz dq bad) win = pr (game C b A Dα Dβ Γ D kz dq bad') win := by
  unfold game pr
  congr 1
  refine ElGamal.outer_bind_congr _ _ _ _ fun α _ => ?_
  refine ElGamal.outer_bind_congr _ _ _ _ fun β _ => ?_
  refine ElGamal.outer_bind_congr _ _ _ _ fun γ _ => ?_
  refine ElGamal.outer_bind_congr _ _ _ _ fun R _ => ?_
  refine ElGamal.outer_bind_congr _ _ _ _ fun k _ => ?_
  have := run_win_bad C b A α R β γ k (dq α R β γ) (bad α R β γ) (bad' α R β γ)
  unfold pr at this
  exact (ENNReal.toReal_eq_toReal_iff' (ne_top_of_le_ne_top ENNReal.one_ne_top
    (ElGamal.outer_le_one _ _)) (ne_top_of_le_ne_top ENNReal.one_ne_top
    (ElGamal.outer_le_one _ _))).mp this

/-! ### The rules agree outside the flags -/

theorem dqReal_dqColl_agree (α : ℕ) (R : Rest) (β γ : ℕ) (ĉ : List Bool)
    (h : ¬ badColl C α R β γ ĉ) : dqReal C α R β γ ĉ = dqColl C α R β γ ĉ := by
  unfold dqReal dqColl
  unfold badColl at h
  rw [if_neg h]

/-- `D` rejects a query in `G` that fails the check. -/
theorem csDec_of_not_passes (R : Rest) (ĉ v₁ w₁ z₁ c : List Bool)
    (hd : decodeArgs 4 ĉ = some [v₁, w₁, z₁, c])
    (hp : ¬ z₁ = C.P.elt (fpE C R (dlogOf C v₁) (dlogOf C w₁) (rhoOf C R.s v₁ w₁))) :
    csDec C R ĉ = PMF.pure [false] := by
  unfold csDec
  rw [hd]
  simp only
  split_ifs
  · unfold decCore; rw [if_neg hp]
  · rfl

theorem dqColl_dqL_agree (α : ℕ) (R : Rest) (β γ : ℕ) (ĉ : List Bool)
    (h : ¬ badL C α R β γ ĉ) : dqColl C α R β γ ĉ = dqL C α R β γ ĉ := by
  unfold dqColl dqL
  by_cases hc : Coll C R β γ ĉ
  · simp [hc]
  · by_cases ho : OffL C α ĉ
    · simp only [hc, ho, true_or, if_true, if_false]
      obtain ⟨v₁, w₁, z₁, c, hd, hv, hw, hne⟩ := ho
      exact csDec_of_not_passes C R ĉ v₁ w₁ z₁ c hd fun hz =>
        h ⟨⟨v₁, w₁, z₁, c, hd, hv, hw, hne⟩, hc, v₁, w₁, z₁, c, hd, hv, hw, hz⟩
    · simp [hc, ho]

/-! ### Sampler steps -/

theorem game_swap_α (b : Bool) (A : Machine 2) {D₁ D₂ : PMF ℕ} {c : ℝ} (hc : 1 ≤ c)
    (h : ∀ a, D₁ a ≤ ENNReal.ofReal c * D₂ a) (Dβ : PMF ℕ) (Γ : ℕ → ℕ → PMF ℕ) (D : PMF ℕ)
    (kz : Rest → ℕ → ℕ → PMF (List Bool)) (dq : ℕ → Rest → ℕ → ℕ → List Bool → PMF (List Bool))
    (bad : ℕ → Rest → ℕ → ℕ → List Bool → Prop) (E : Set (List Bool × (List (List Bool) × Bool))) :
    |pr (game C b A D₁ Dβ Γ D kz dq bad) E - pr (game C b A D₂ Dβ Γ D kz dq bad) E| ≤ c - 1 :=
  ElGamal.close_of_le hc h _ E

theorem game_swap_β (b : Bool) (A : Machine 2) (Dα : PMF ℕ) {D₁ D₂ : PMF ℕ} {c : ℝ} (hc : 1 ≤ c)
    (h : ∀ a, D₁ a ≤ ENNReal.ofReal c * D₂ a) (Γ : ℕ → ℕ → PMF ℕ) (D : PMF ℕ)
    (kz : Rest → ℕ → ℕ → PMF (List Bool)) (dq : ℕ → Rest → ℕ → ℕ → List Bool → PMF (List Bool))
    (bad : ℕ → Rest → ℕ → ℕ → List Bool → Prop) (E : Set (List Bool × (List (List Bool) × Bool))) :
    |pr (game C b A Dα D₁ Γ D kz dq bad) E - pr (game C b A Dα D₂ Γ D kz dq bad) E| ≤ c - 1 :=
  CSKit.abs_outer_bind_sub_le _ _ _ E fun _ _ => ElGamal.close_of_le hc h _ E

theorem game_swap_γ (b : Bool) (A : Machine 2) (Dα Dβ : PMF ℕ) {Γ₁ Γ₂ : ℕ → ℕ → PMF ℕ} {c : ℝ}
    (hc : 1 ≤ c) (h : ∀ α β a, Γ₁ α β a ≤ ENNReal.ofReal c * Γ₂ α β a) (D : PMF ℕ)
    (kz : Rest → ℕ → ℕ → PMF (List Bool)) (dq : ℕ → Rest → ℕ → ℕ → List Bool → PMF (List Bool))
    (bad : ℕ → Rest → ℕ → ℕ → List Bool → Prop) (E : Set (List Bool × (List (List Bool) × Bool))) :
    |pr (game C b A Dα Dβ Γ₁ D kz dq bad) E - pr (game C b A Dα Dβ Γ₂ D kz dq bad) E| ≤ c - 1 :=
  CSKit.abs_outer_bind_sub_le _ _ _ E fun α _ =>
    CSKit.abs_outer_bind_sub_le _ _ _ E fun β _ => ElGamal.close_of_le hc (h α β) _ E

/-- `uniformZ q ≥ (1 − 1/q) · uniformNe q x` pointwise. -/
theorem uniformZ_ge_uniformNe {q : ℕ} (hq : 2 ≤ q) (x : ℕ) (hx : x < q) (a : ℕ) :
    ENNReal.ofReal (1 - 1 / (q : ℝ)) * uniformNe q x a ≤ uniformZ q a := by
  have hne : ((Finset.range q).erase x).Nonempty := by
    by_cases hx0 : x = 0
    · exact ⟨1, Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩⟩
    · exact ⟨0, Finset.mem_erase.mpr ⟨Ne.symm hx0, Finset.mem_range.mpr (by omega)⟩⟩
  unfold uniformNe
  rw [dif_pos hne, Cslib.Probability.PMF.uniformOfFinset_apply, uniformZ_apply (by omega)]
  have hcard : ((Finset.range q).erase x).card = q - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hx), Finset.card_range]
  split_ifs with ha ha'
  · rw [hcard]
    have hq1 : (1 : ℝ) - 1 / q = ((q - 1 : ℕ) : ℝ) / q := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]; field_simp
    rw [hq1, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast,
      ENNReal.ofReal_natCast, div_eq_mul_inv, mul_comm ((q - 1 : ℕ) : ℝ≥0∞), mul_assoc,
      ENNReal.mul_inv_cancel (by exact_mod_cast (show q - 1 ≠ 0 by omega)) (ENNReal.natCast_ne_top _), mul_one]
  · exact absurd (Finset.mem_range.mp (Finset.mem_of_mem_erase ‹_›)) ha'
  · simp
  · simp

/-- **Games 2 → 3**: `γ ←R Z_q` versus `γ ←R Z_q \ {αβ}` moves every probability by at most
`1/q`. -/
theorem game_gU_gNe (hq : 2 ≤ C.P.q) (b : Bool) (A : Machine 2) (Dα Dβ : PMF ℕ) (D : PMF ℕ)
    (kz : Rest → ℕ → ℕ → PMF (List Bool)) (dq : ℕ → Rest → ℕ → ℕ → List Bool → PMF (List Bool))
    (bad : ℕ → Rest → ℕ → ℕ → List Bool → Prop) (E : Set (List Bool × (List (List Bool) × Bool))) :
    |pr (game C b A Dα Dβ (gU C) D kz dq bad) E - pr (game C b A Dα Dβ (gNe C) D kz dq bad) E| ≤
      1 / (C.P.q : ℝ) := by
  have hq' : (0 : ℝ) < C.P.q := by exact_mod_cast (show 0 < C.P.q by omega)
  refine CSKit.abs_outer_bind_sub_le _ _ _ E fun α _ =>
    CSKit.abs_outer_bind_sub_le _ _ _ E fun β _ => ?_
  refine CSKit.close_of_ge (by positivity) ?_ (fun a => ?_) _ E
  · rw [div_le_one hq']; exact_mod_cast (show 1 ≤ C.P.q by omega)
  · exact uniformZ_ge_uniformNe hq _ (Nat.mod_lt _ (by omega)) a

end CramerShoup

end Foundations
