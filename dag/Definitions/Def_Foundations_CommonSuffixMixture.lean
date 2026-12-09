import Definitions.Def_Foundations_CommonSuffixSecurity

/-! # A uniform bound for key-independent multi-query adversaries
The cost ceiling ranges over all possible legal outputs of the list adversary.
Each individual probe hardwires only its own list. -/
namespace Foundations.CommonSuffixMixture
open SigabaNeo Cslib PrefixFreePRF HashExtensionBlock CommonSuffixBound
open HashExtensionPair (admissible extendable value)
abbrev Batch (M : Type) (Q : ℕ) := Σ j : Fin (Q+1), Fin j.val ↪ M

noncomputable def ceiling {M : Type} [Fintype M] [DecidableEq M] (p : Params) (msg : M ↪ Msg) (Q : ℕ) :=
  (Finset.univ : Finset (Batch M Q)).sup (fun b => CommonSuffixSecurity.budget p (List.ofFn (queries p (b.2.trans msg))))

noncomputable def error {M : Type} [Fintype M] [DecidableEq M] (p : Params) (msg : M ↪ Msg) (Q : ℕ) :=
  Real.sqrt ((ceiling p msg Q : ℝ)/2^p.secBits) + (Q.choose 2 : ℝ)/2^p.outLen

theorem each {M : Type} [Fintype M] [DecidableEq M] (p : Params) (I : Impl PRF.sig)
    (hw : WellFormed p I) (hs : PrefixFreeSecure p I) (he : extendable p I)
    (msg : M ↪ Msg) (hm : ∀ i, admissible p (msg i)) (L Q : ℕ) (hl : ∀ i, (msg i).length ≤ L)
    (space : L*Q < 2^p.blockLen) (b : Batch M Q) :
    original p I (b.2.trans msg) ≤ error p msg Q := by
  have bound : b.1.val ≤ Q := Nat.le_of_lt_succ b.1.isLt
  have h := CommonSuffixSecurity.result p I hw hs he (b.2.trans msg) (fun i => hm (b.2 i))
    (fun i => hl (b.2 i)) ((Nat.mul_le_mul_left L bound).trans_lt space)
  apply h.trans
  unfold error
  apply add_le_add
  · apply Real.sqrt_le_sqrt
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast Finset.le_sup (s := Finset.univ) (f := fun d : Batch M Q =>
      CommonSuffixSecurity.budget p (List.ofFn (queries p (d.2.trans msg)))) (Finset.mem_univ b)
  · gcongr

theorem mixed {M : Type} [Fintype M] [DecidableEq M] (p : Params) (I : Impl PRF.sig)
    (hw : WellFormed p I) (hs : PrefixFreeSecure p I) (he : extendable p I)
    (msg : M ↪ Msg) (hm : ∀ i, admissible p (msg i)) (L Q : ℕ) (hl : ∀ i, (msg i).length ≤ L)
    (space : L*Q < 2^p.blockLen) (D : PMF (Batch M Q)) :
    prob (D.bind (fun b => (uniformWord p.keyLen).map fun k => decide
      (¬Function.Injective (value p I k ∘ (b.2.trans msg))))) (·=true) ≤ error p msg Q := by
  apply HashPrediction.mix_le _ _ _ (by unfold error; positivity)
  intro b
  have h := each p I hw hs he msg hm L Q hl space b
  unfold original prob at *
  rw [PMF.toOuterMeasure_map_apply]
  simpa only [Set.preimage,Set.mem_setOf_eq,decide_eq_true_eq] using h

end Foundations.CommonSuffixMixture
