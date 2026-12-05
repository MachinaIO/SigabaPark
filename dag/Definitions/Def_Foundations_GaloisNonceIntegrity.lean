import Definitions.Def_Foundations_GaloisNonceTranscript
import Definitions.Def_Foundations_GaloisConcreteEncoding

/-! Adaptive full-tag integrity with one independent nonce-mask table,
including the terminal lookup at an adaptively chosen nonce. -/
namespace Foundations.GaloisNonceIntegrity
open SigabaNeo Cslib Probability.PMF GaloisLengths GaloisCounter GaloisNonceTranscript
open GaloisPolynomial GaloisConcreteEncoding GaloisConcreteField

noncomputable abbrev hash := digest block.toEmbedding lengthBlock.toEmbedding

theorem attempt (B : ℕ) (log : Log R) (z : Candidate R) :
    prob ((uniformOfFintype R).bind (fun k => score hash k B log z)) (·=true) ≤ ((B+1 : ℕ) : ℝ)/2^128 := by
  classical
  cases ho : log.lookup z.1 with
  | none =>
    apply GaloisMaskGame.bind_bound _ _ _ _ (by positivity)
    intro k
    simp only [score,cache,ho,Option.map_none,Option.elim_none]
    have eq : (uniformOfFintype R).map (fun a => check B log z (hash k z.2.1+a)) =
        (uniformOfFintype R).map (check B log z) := by
      conv_rhs => rw [← uniformOfFintype_map_add_left (hash k z.2.1)]
      rw [PMF.map_comp]; rfl
    rw [eq]
    by_cases hb : blocks z.2.1 ≤ B
    · have he : check B log z = fun t => decide (t=z.2.2) := by funext t; simp [check,ho,hb]
      have hf := GaloisMaskForgery.fresh hash B k [] z.2.1 z.2.2
      simp only [GaloisMaskForgery.score,GaloisMaskGame.hidden,card] at hf
      rw [he,hf]
      simp only [Nat.cast_pow,Nat.cast_ofNat]
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast Nat.le_add_left 1 B
    · have he : check B log z = fun _ => false := by funext t; simp [check,ho,hb]
      rw [he]
      simp [prob,PMF.toOuterMeasure_map_apply]; positivity
  | some old =>
    obtain ⟨x,t⟩ := old
    simp only [score,cache,ho,Option.map_some,Option.elim_some,PMF.pure_map]
    change prob ((uniformOfFintype R).bind (PMF.pure ∘ _)) _ ≤ _
    rw [PMF.bind_pure_comp]
    unfold prob
    rw [PMF.toOuterMeasure_map_apply]
    by_cases ok : blocks z.2.1≤B ∧ blocks x≤B ∧ x≠z.2.1
    · have he : (fun k => check B log z (hash k z.2.1+(t-hash k x))) ⁻¹' {b | b=true} =
          {k | hash k x - hash k z.2.1 = t-z.2.2} := by
        ext k
        simp [check,ho,ok.1,ok.2.1,ok.2.2]
        constructor <;> intro H <;> linear_combination -H
      rw [he]
      exact (probability block.toEmbedding lengthBlock.toEmbedding card x z.2.1 ok.2.2 (t-z.2.2)).trans
        (by apply div_le_div_of_nonneg_right _ (by positivity); exact_mod_cast Nat.add_le_add_right (max_le ok.2.1 ok.1) 1)
    · have he : (fun k => check B log z (hash k z.2.1+(t-hash k x))) ⁻¹' {b | b=true} = ∅ := by
        ext k
        simp [check,ho] at *
        tauto
      rw [he]; simp; positivity

noncomputable def game (B Q : ℕ) (ask : Log R → PMF Query) (submit : Log R → PMF (Candidate R)) :=
  (uniformOfFintype R).bind fun k => (uniformOfFintype (Nonce → R)).bind fun mask =>
    tablePlay hash k mask B ask submit Q []

theorem secure (B Q : ℕ) (ask : Log R → PMF Query) (submit : Log R → PMF (Candidate R)) :
    prob (game B Q ask submit) (·=true) ≤ ((B+1 : ℕ) : ℝ)/2^128 := by
  have h (k : R) : (uniformOfFintype (Nonce → R)).bind (fun mask => tablePlay hash k mask B ask submit Q []) =
      (transcript ask Q []).bind (fun l => (submit l).bind (score hash k B l)) := by
    have ce : cache hash k [] = fun _ => none := by funext n; rfl
    simpa only [ce,RandomOracle.complete_empty,pi_uniformOfFintype] using simulate hash k B ask submit Q []
  simp only [game,h]
  rw [PMF.bind_comm]
  apply GaloisMaskGame.bind_bound _ _ _ _ (by positivity)
  intro l
  rw [PMF.bind_comm]
  apply GaloisMaskGame.bind_bound _ _ _ _ (by positivity)
  exact attempt B l

end Foundations.GaloisNonceIntegrity
