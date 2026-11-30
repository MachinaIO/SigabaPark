import Definitions.Def_Foundations_CipherWordTest
import Definitions.Def_Foundations_CipherPredictions
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.UniformPoint

/-! The reductions behind Theorems 2.7–2.9 choose fixed equal-length challenge
messages. Averaging their certified bounds gives bounds for the book games,
even when the message distribution has a non-dyadic denominator. -/
namespace Foundations.CipherFixedQuery
open SigabaNeo Cslib.Probability.PMF

theorem recovery {M : Type} [Fintype M] [Nonempty M] (p : Cipher.Params) (im : Impl Cipher.sig)
    (hs : Cipher.SemanticallySecure p im) (enc : M → List Bool) (hi : Function.Injective enc)
    (L : ℕ) (hL : L ∈ p.msgLens) (hl : ∀ m, (enc m).length = L) (A : Machine) :
    let game := (uniformOfFintype M).bind fun m =>
      ((Cipher.cipherLaw p im (enc m)).bind A.run).map (fun w => decide (w=enc m))
    (game true).toReal - 1/(Fintype.card M : ℝ) ≤ wordError p im L L A := by
  classical
  intro game
  let a : M := Classical.arbitrary M
  let dummy := (Cipher.cipherLaw p im (enc a)).bind A.run
  have legal (m : M) : Cipher.IsMsg p (enc m) := by
    change (enc m).length ∈ p.msgLens
    rwa [hl]
  have one (m : M) :
      (((Cipher.cipherLaw p im (enc m)).bind A.run) (enc m)).toReal ≤
        (dummy (enc m)).toReal + wordError p im L L A := by
    have h := outcome_gap p im hs (enc m) (enc a) (enc m) (legal m) (legal a)
      ((hl m).trans (hl a).symm) A
    rw [hl] at h
    linarith [(le_abs_self _).trans h]
  have tot : ∑ m, (dummy (enc m)).toReal ≤ 1 := by
    have h := ENNReal.tsum_comp_le_tsum_of_injective hi (fun w => dummy w)
    rw [tsum_fintype,dummy.tsum_coe] at h
    have := ENNReal.toReal_mono (by simp) h
    simpa [ENNReal.toReal_sum (fun m _ => dummy.apply_ne_top (enc m))] using this
  have sum := Finset.sum_le_sum (s := Finset.univ) (fun m _ => one m)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at sum
  have hcard : 0 < (Fintype.card M : ℝ) := by exact_mod_cast Fintype.card_pos
  dsimp only [game]
  simp only [bind_apply_toReal,uniformOfFintype_apply,ENNReal.toReal_inv,ENNReal.toReal_natCast,
    map_decide_eq_apply_true,← Finset.mul_sum]
  rw [inv_mul_eq_div]
  apply (sub_le_iff_le_add).2
  apply (div_le_iff₀ hcard).2
  field_simp
  nlinarith

noncomputable def paritySuccess (p : Cipher.Params) (im : Impl Cipher.sig) (A : Machine)
    (n : ℕ) : ℝ :=
  let correct := fun (b : Bool) (t : Fin n → Bool) =>
    let m := b :: List.ofFn t
    let a := A.acceptProb (Cipher.cipherLaw p im m)
    if CipherPredictions.parity (b,t) then a else 1-a
  ∑ t, ((uniformOfFintype (Fin n → Bool)) t).toReal * ((correct false t+correct true t)/2)

theorem parity (p : Cipher.Params) (im : Impl Cipher.sig) (hs : Cipher.SemanticallySecure p im)
    (n : ℕ) (hn : n+1 ∈ p.msgLens) (A : Machine) :
    |paritySuccess p im A n-1/2| ≤
      Real.sqrt ((factor im (n+1) : ℝ)*A.cost/2^p.secBits)/2 := by
  let U := uniformOfFintype (Fin n → Bool)
  let acc := fun (b : Bool) (t : Fin n → Bool) => A.acceptProb (Cipher.cipherLaw p im (b::List.ofFn t))
  let correct := fun (b : Bool) (t : Fin n → Bool) =>
    if CipherPredictions.parity (b,t) then acc b t else 1-acc b t
  let e := Real.sqrt ((factor im (n+1) : ℝ)*A.cost/2^p.secBits)
  have pair (t : Fin n → Bool) : |(correct false t+correct true t)/2-1/2| ≤ e/2 := by
    have legal (b : Bool) : Cipher.IsMsg p (b::List.ofFn t) := by
      change (b::List.ofFn t).length ∈ p.msgLens; simpa using hn
    have gap := pointwise p im hs (false::List.ofFn t) (true::List.ofFn t)
      (legal false) (legal true) rfl A
    change |acc false t-acc true t| ≤ _ at gap
    simp only [List.length_cons,List.length_ofFn] at gap
    have flip : CipherPredictions.parity (true,t) = !CipherPredictions.parity (false,t) :=
      CipherPredictions.parity_flip (false,t)
    change |acc false t - acc true t| ≤ e at gap
    rw [abs_le] at gap ⊢
    cases h : CipherPredictions.parity (false,t) <;>
      simp [correct,flip,h] <;> constructor <;> linarith [gap.1,gap.2]
  have sum1 : ∑ t, (U t).toReal = 1 := by
    rw [← ENNReal.toReal_one,← U.tsum_coe,tsum_fintype,ENNReal.toReal_sum (fun t _ => U.apply_ne_top t)]
  change |(∑ t, (U t).toReal * ((correct false t+correct true t)/2))-1/2| ≤ e/2
  rw [show (1/2:ℝ) = ∑ t, (U t).toReal*(1/2) by rw [← Finset.sum_mul,sum1,one_mul],
      ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ t, (U t).toReal*(e/2) := Finset.sum_le_sum fun t _ => by
      rw [← mul_sub,abs_mul,abs_of_nonneg ENNReal.toReal_nonneg]
      exact mul_le_mul_of_nonneg_left (pair t) ENNReal.toReal_nonneg
    _ = _ := by rw [← Finset.sum_mul,sum1,one_mul]
end Foundations.CipherFixedQuery

namespace Foundations.CipherFixedQuery
open SigabaNeo Cslib.Probability.PMF

/-- Code the four legal wagers by two bits. An illegal output loses. -/
def betWord (b : Fin 4) := [decide (2 ≤ b.val), decide (b.val % 2 = 1)]

noncomputable def rouletteSuccess (p : Cipher.Params) (im : Impl Cipher.sig)
    (enc : Fin 37 → List Bool) (A : Machine) : ℝ :=
  (∑ r : Fin 37, ∑ b : Fin 4, if CipherPredictions.wins r b then
    (((Cipher.cipherLaw p im (enc r)).bind A.run) (betWord b)).toReal else 0)/37

theorem roulette (p : Cipher.Params) (im : Impl Cipher.sig) (hs : Cipher.SemanticallySecure p im)
    (enc : Fin 37 → List Bool) (L : ℕ) (hL : L ∈ p.msgLens)
    (hl : ∀ r, (enc r).length = L) (A : Machine) :
    rouletteSuccess p im enc A - 18/37 ≤ 4*wordError p im L 2 A := by
  let law := fun r => (Cipher.cipherLaw p im (enc r)).bind A.run
  let e := wordError p im L 2 A
  have legal (r) : Cipher.IsMsg p (enc r) := by change (enc r).length ∈ p.msgLens; rwa [hl]
  have he : 0 ≤ e := Real.sqrt_nonneg _
  have one (r : Fin 37) (b : Fin 4) :
      (if CipherPredictions.wins r b then ((law r) (betWord b)).toReal else 0) ≤
      (if CipherPredictions.wins r b then ((law 0) (betWord b)).toReal else 0)+e := by
    have h := outcome_gap p im hs (enc r) (enc 0) (betWord b) (legal r) (legal 0)
      ((hl r).trans (hl 0).symm) A
    rw [hl] at h
    change |((law r) (betWord b)).toReal-((law 0) (betWord b)).toReal| ≤ e at h
    cases CipherPredictions.wins r b <;> simp <;> linarith [(le_abs_self _).trans h]
  have tot : ∑ b : Fin 4, ((law 0) (betWord b)).toReal ≤ 1 := by
    have inj : Function.Injective betWord := by decide
    have h := ENNReal.tsum_comp_le_tsum_of_injective inj (fun w => law 0 w)
    rw [tsum_fintype,(law 0).tsum_coe] at h
    simpa [ENNReal.toReal_sum (fun b _ => (law 0).apply_ne_top (betWord b))] using
      ENNReal.toReal_mono (by simp) h
  have fair (b : Fin 4) :
      (∑ r : Fin 37, if CipherPredictions.wins r b then ((law 0) (betWord b)).toReal else 0) =
        18*((law 0) (betWord b)).toReal := by
    have card : (Finset.univ.filter (fun r : Fin 37 => CipherPredictions.wins r b)).card = 18 := by
      fin_cases b <;> decide
    rw [← Finset.sum_filter,Finset.sum_const,card]; simp
  have sum := Finset.sum_le_sum (s := Finset.univ) (fun r _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun b _ => one r b))
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at sum
  rw [Finset.sum_comm (f := fun (r : Fin 37) (b : Fin 4) =>
      if CipherPredictions.wins r b then ((law 0) (betWord b)).toReal else 0)] at sum
  simp only [fair,← Finset.mul_sum] at sum
  unfold rouletteSuccess
  change (∑ r, ∑ b, if CipherPredictions.wins r b then ((law r) (betWord b)).toReal else 0)/37-18/37 ≤ 4*e
  norm_num1 at sum
  linarith
end Foundations.CipherFixedQuery
