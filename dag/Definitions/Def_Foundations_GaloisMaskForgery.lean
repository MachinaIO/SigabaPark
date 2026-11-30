import Definitions.Def_Foundations_GaloisMaskGame

/-! In the independent-mask game a forgery selects either an earlier query
index or a previously unused nonce. The latter draws a new uniform mask. -/
namespace Foundations.GaloisMaskForgery
open SigabaNeo GaloisLengths GaloisMaskGame Cslib.Probability.PMF
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
abbrev Attempt (F : Type) := Option ℕ × Input × F

noncomputable def score (h : F → Input → F) (B : ℕ) (k : F) (log : Log F) (z : Attempt F) : PMF Bool :=
  match z.1 with
  | some j => PMF.pure (verify h B k log (j,z.2))
  | none => (masked h k z.2.1).map (fun t => decide (t=z.2.2))

noncomputable def game (h : F → Input → F) (B Q : ℕ) (ask : Log F → PMF Input)
    (submit : Log F → PMF (Attempt F)) :=
  (uniformOfFintype F).bind fun k => (transcript ask (masked h k) Q []).bind fun log =>
    (submit log).bind (score h B k log)

theorem deferred (h : F → Input → F) (B Q : ℕ) (ask : Log F → PMF Input)
    (submit : Log F → PMF (Attempt F)) :
    game h B Q ask submit =
      (transcript ask (fun _ => uniformOfFintype F) Q []).bind fun log => (submit log).bind fun z =>
        (uniformOfFintype F).bind fun k => score h B k log z := by
  simp only [game,GaloisMaskGame.hidden]
  rw [PMF.bind_comm]
  apply congrArg (PMF.bind _)
  funext log
  rw [PMF.bind_comm]

theorem fresh (h : F → Input → F) (B : ℕ) (k : F) (log : Log F) (x : Input) (t : F) :
    prob (score h B k log (none,x,t)) (·=true) = 1/(Fintype.card F : ℝ) := by
  classical
  simp only [score,GaloisMaskGame.hidden,prob,PMF.toOuterMeasure_map_apply]
  have eq : (fun z : F => decide (z=t)) ⁻¹' {b | b=true} = {t} := by ext z; simp
  rw [eq,toOuterMeasure_uniformOfFintype_toReal]
  simp
  have hs : (Finset.univ.filter (fun z : F => z=t))={t} := by ext z; simp
  rw [hs]; simp

theorem bound (block : Block ↪ F) (tag : (Length × Length) ↪ F) (card : Fintype.card F = 2^128)
    (B Q : ℕ) (ask : Log F → PMF Input) (submit : Log F → PMF (Attempt F)) :
    prob (game (digest block tag) B Q ask submit) (·=true) ≤ ((B+1 : ℕ) : ℝ)/2^128 := by
  classical
  rw [deferred]
  apply bind_bound _ _ _ _ (by positivity)
  intro log
  apply bind_bound _ _ _ _ (by positivity)
  rintro ⟨j,x,t⟩
  cases j with
  | none =>
    apply bind_bound _ _ _ _ (by positivity)
    intro k
    rw [fresh,card]
    simp only [Nat.cast_pow,Nat.cast_ofNat]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast Nat.le_add_left 1 B
  | some j =>
    change prob ((uniformOfFintype F).bind (PMF.pure ∘ (fun k => verify (digest block tag) B k log (j,x,t)))) _ ≤ _
    rw [PMF.bind_pure_comp]
    unfold prob
    rw [PMF.toOuterMeasure_map_apply]
    cases he : log[j]? with
    | none => simp [verify,he]; positivity
    | some v =>
      obtain ⟨y,a⟩ := v
      by_cases ok : y ≠ x ∧ max (blocks y) (blocks x) ≤ B
      · have seteq : (fun k => verify (digest block tag) B k log (j,x,t)) ⁻¹' {b | b=true} =
            {k | digest block tag k y - digest block tag k x = a-t} := by
          ext k; simp [verify,he,ok.1,ok.2]
          constructor <;> intro e <;> linear_combination -e
        rw [seteq]
        exact (probability block tag card y x ok.1 _).trans (by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact_mod_cast Nat.add_le_add_right ok.2 1)
      · have emp : (fun k => verify (digest block tag) B k log (j,x,t)) ⁻¹' {b | b=true} = ∅ := by
          ext k; rcases not_and_or.mp ok with h|h <;> simp_all [verify,he]
        rw [emp]; simp; positivity

end Foundations.GaloisMaskForgery
