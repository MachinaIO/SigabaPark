import Definitions.Def_Foundations_GaloisDomains
import Definitions.Def_Foundations_CramerShoup_Reject

/-! The nonce-respecting ideal-mask authentication game. Each admitted encryption receives
a fresh independent mask. A forgery may pick any previously answered nonce after seeing
all tags. Query inputs and the final submission can use independent private randomness. -/
namespace Foundations.GaloisMaskGame
open SigabaNeo GaloisLengths Cslib.Probability.PMF
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
abbrev Log (F : Type) := List (Input × F)
abbrev Submission (F : Type) := ℕ × Input × F

noncomputable def transcript (ask : Log F → PMF Input) (reply : Input → PMF F) :
    ℕ → Log F → PMF (Log F)
  | 0, xs => PMF.pure xs
  | n+1, xs => (ask xs).bind fun x => (reply x).bind fun t => transcript ask reply n ((x,t)::xs)

noncomputable def masked (h : F → Input → F) (k : F) (x : Input) :=
  (uniformOfFintype F).map (fun r => h k x + r)

theorem hidden (h : F → Input → F) (k : F) : masked h k = fun _ => uniformOfFintype F := by
  funext x
  exact uniformOfFintype_map_add_left _

/-- The chosen index identifies a previously answered nonce. Recover its mask from its
recorded tag, then check the candidate authentication equation. -/
noncomputable def verify (h : F → Input → F) (B : ℕ) (k : F) (log : Log F) (z : Submission F) : Bool := by
  classical
  exact match log[z.1]? with
  | none => false
  | some (x,t) => decide (x ≠ z.2.1 ∧ max (blocks x) (blocks z.2.1) ≤ B ∧
      h k z.2.1 + (t - h k x) = z.2.2)

noncomputable def game (h : F → Input → F) (B Q : ℕ)
    (ask : Log F → PMF Input) (submit : Log F → PMF (Submission F)) :=
  (uniformOfFintype F).bind fun k => (transcript ask (masked h k) Q []).bind fun log =>
    (submit log).map (verify h B k log)

theorem deferred (h : F → Input → F) (B Q : ℕ)
    (ask : Log F → PMF Input) (submit : Log F → PMF (Submission F)) :
    game h B Q ask submit =
    (transcript ask (fun _ => uniformOfFintype F) Q []).bind fun log => (submit log).bind fun z =>
      (uniformOfFintype F).map fun k => verify h B k log z := by
  simp only [game,hidden]
  rw [PMF.bind_comm]
  congr 1
  funext log
  simp only [← PMF.bind_pure_comp,Function.comp_def]
  rw [PMF.bind_comm]

theorem bind_bound {X Y : Type} (μ : PMF X) (K : X → PMF Y) (P : Y → Prop) (r : ℝ)
    (hr : 0 ≤ r) (h : ∀ x, prob (K x) P ≤ r) : prob (μ.bind K) P ≤ r := by
  unfold prob at *
  rw [← ENNReal.toReal_ofReal hr]
  apply ENNReal.toReal_mono ENNReal.ofReal_ne_top
  apply CramerShoup.outer_bind_le_const
  intro x _
  exact (ENNReal.le_ofReal_iff_toReal_le (toOuterMeasure_ne_top _ _) hr).mpr (h x)

theorem bound (block : Block ↪ F) (tag : (Length × Length) ↪ F) (card : Fintype.card F = 2^128)
    (B Q : ℕ) (ask : Log F → PMF Input) (submit : Log F → PMF (Submission F)) :
    prob (game (digest block tag) B Q ask submit) (· = true) ≤ ((B+1 : ℕ) : ℝ)/2^128 := by
  classical
  rw [deferred]
  apply bind_bound _ _ _ _ (by positivity)
  intro log
  apply bind_bound _ _ _ _ (by positivity)
  intro z
  unfold prob
  rw [PMF.toOuterMeasure_map_apply]
  cases he : log[z.1]? with
  | none => simp [verify,he]; positivity
  | some v =>
    obtain ⟨x,t⟩ := v
    by_cases ok : x ≠ z.2.1 ∧ max (blocks x) (blocks z.2.1) ≤ B
    · have seteq : (fun k => verify (digest block tag) B k log z) ⁻¹' {b | b=true} =
          {k | digest block tag k x - digest block tag k z.2.1 = t-z.2.2} := by
        ext k
        simp [verify,he,ok.1,ok.2]
        constructor <;> intro a <;> linear_combination -a
      rw [seteq]
      exact (probability block tag card x z.2.1 ok.1 _).trans (by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact_mod_cast Nat.add_le_add_right ok.2 1)
    · have empty : (fun k => verify (digest block tag) B k log z) ⁻¹' {b | b=true} = ∅ := by
        ext k
        rcases not_and_or.mp ok with hx | hb <;> simp_all [verify,he]
      rw [empty]; simp; positivity

end Foundations.GaloisMaskGame
