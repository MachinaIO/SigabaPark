import Definitions.Def_Foundations_GaloisPrefixBound
import Definitions.Def_Foundations_GaloisNonceIntegrity

/-! Section 9.7. An adaptive shortened-tag forgery in the independent-mask
experiment. Earlier full tags can be supplied to the strategy; projecting
them before use gives the ordinary truncated-tag interface. -/
set_option maxRecDepth 4096
namespace Foundations.GaloisShortForgery
open Cslib SigabaNeo Probability.PMF GaloisLengths GaloisNonceTranscript GaloisCounter
open GaloisPolynomial GaloisConcreteField GaloisPrefixBound GaloisNonceIntegrity

abbrev Attempt (t : ℕ) := Nonce × Input × BitString t

noncomputable def score (t u : ℕ) (hw : t+u=128) (B : ℕ) (k : R)
    (log : Log R) (z : Attempt t) : PMF Bool := by
  classical
  exact match log.lookup z.1 with
  | none => (uniformOfFintype R).map (fun m => decide
      (blocks z.2.1 ≤ B ∧ tagPrefix t u hw (hash k z.2.1+m)=z.2.2))
  | some (old,a) => PMF.pure (decide (old≠z.2.1 ∧ max (blocks old) (blocks z.2.1) ≤ B ∧
      tagPrefix t u hw (hash k z.2.1+(a-hash k old))=z.2.2))

theorem fresh (t u : ℕ) (hw : t+u=128) (h : R) (tag : BitString t) :
    prob (uniformOfFintype R) (fun m => tagPrefix t u hw (h+m)=tag) ≤ (1:ℝ)/2^t := by
  apply le_trans (project _ _ t u hw tag 1 ?_) (by simp)

  intro a
  have he : {m : R | h+m=a} = {a-h} := by ext m; simp; constructor <;> intro e <;> linear_combination e
  unfold prob
  rw [he,toOuterMeasure_uniformOfFintype_toReal]
  have hs : (Finset.univ.filter fun x : R => x∈({a-h}:Set R))={a-h} := by ext; simp
  simp only [Set.toFinset_ofPred,hs,Finset.card_singleton,card,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,le_refl]

theorem terminal (t u : ℕ) (hw : t+u=128) (B : ℕ) (l : Log R) (z : Attempt t) :
    prob ((uniformOfFintype R).bind fun k => score t u hw B k l z) (·=true) ≤
      ((B+1:ℕ):ℝ)/2^t := by
  classical
  cases e : l.lookup z.1 with
  | none =>
    apply GaloisMaskGame.bind_bound _ _ _ _ (by positivity)
    intro k
    simp only [score,e]
    by_cases hb : blocks z.2.1≤B
    · simp only [hb,true_and,prob,PMF.toOuterMeasure_map_apply]
      change prob (uniformOfFintype R) (fun m => decide _=true) ≤ _
      simp only [decide_eq_true_eq]
      apply (fresh ..).trans
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast Nat.le_add_left 1 B
    · simp [hb,prob,PMF.toOuterMeasure_map_apply];positivity
  | some p =>
    obtain ⟨old,a⟩ := p
    simp only [score,e]
    change prob ((uniformOfFintype R).bind (PMF.pure ∘ _)) _ ≤ _
    rw [PMF.bind_pure_comp]
    unfold prob
    rw [PMF.toOuterMeasure_map_apply]
    by_cases ok : old≠z.2.1 ∧ max (blocks old) (blocks z.2.1)≤B
    · change prob (uniformOfFintype R) (fun k => decide _=true) ≤ _
      simp only [decide_eq_true_eq,ne_eq,ok.1,ok.2,not_false_eq_true,true_and]
      apply (altered t u hw old z.2.1 ok.1 a z.2.2).trans
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast Nat.add_le_add_right ok.2 1
    · have em : (fun k => decide (old≠z.2.1 ∧ max (blocks old) (blocks z.2.1)≤B ∧
            tagPrefix t u hw (hash k z.2.1+(a-hash k old))=z.2.2)) ⁻¹' {b | b=true} = ∅ := by
        ext k; simp; intro hn hl hr _; exact ok ⟨hn,max_le hl hr⟩
      rw [em];simp;positivity

noncomputable def game (t u : ℕ) (hw : t+u=128) (B Q : ℕ) (ask : Log R → PMF Query)
    (send : Log R → PMF (Attempt t)) :=
  (transcript ask Q []).bind fun l => (send l).bind fun z =>
    (uniformOfFintype R).bind fun k => score t u hw B k l z

theorem integrity (t u : ℕ) (hw : t+u=128) (B Q : ℕ) (ask : Log R → PMF Query)
    (send : Log R → PMF (Attempt t)) :
    prob (game t u hw B Q ask send) (·=true) ≤ ((B+1:ℕ):ℝ)/2^t := by
  apply GaloisMaskGame.bind_bound _ _ _ _ (by positivity)
  intro l
  apply GaloisMaskGame.bind_bound _ _ _ _ (by positivity)
  exact terminal t u hw B l

end Foundations.GaloisShortForgery
