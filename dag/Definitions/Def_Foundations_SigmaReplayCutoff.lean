import Definitions.Def_Foundations_SigmaReplayLoop
import CslibFrontier.Probability.PMF.Expect

/-! # Global cutoff for the compiled replay loop
For any nonnegative potential paying one unit for each live round in
conditional expectation, the probability of still having a pending replay
after the shared K rounds is at most the initial potential divided by K. -/
namespace Foundations.SigmaReplayCutoff
open SigabaNeo Cslib SigmaReplayQueue SigmaReplayLoop SigmaShares
open scoped ENNReal
noncomputable def mean {A : Type} (D : PMF A) (f : A → ℝ≥0∞) := ∑' a,D a*f a
def busy (s : State) : ℝ≥0∞ := if s.flags.headD false then 1 else 0

theorem mean_pure {A : Type} (a : A) (f : A → ℝ≥0∞) : mean (PMF.pure a) f=f a := by
  classical
  simp [mean,PMF.pure_apply]
theorem mean_bind {A B : Type} (μ : PMF A) (f : A → PMF B) (g : B → ℝ≥0∞) :
    mean (μ.bind f) g=mean μ (fun a => mean (f a) g) := Probability.PMF.tsum_bind_mul .. 
theorem mean_mono {A : Type} (μ : PMF A) (f g : A → ℝ≥0∞) (le : ∀ a∈μ.support,f a≤g a) :
    mean μ f ≤ mean μ g := by
  apply tsum_le_tsum;intro a
  by_cases h : a∈μ.support
  · exact mul_le_mul_right (le a h) _
  · simp [(PMF.apply_eq_zero_iff _ _).mpr h]
theorem mean_add {A : Type} (μ : PMF A) (f g : A → ℝ≥0∞) :
    mean μ (fun a => f a+g a)=mean μ f+mean μ g := by simp [mean,mul_add,ENNReal.tsum_add]
theorem mean_scale {A : Type} (μ : PMF A) (c : ℝ≥0∞) (f : A → ℝ≥0∞) :
    mean μ (fun a => c*f a)=c*mean μ f := by
  simp only [mean,←ENNReal.tsum_mul_left];congr 1;funext a;ring
theorem mean_const {A : Type} (μ : PMF A) (c : ℝ≥0∞) : mean μ (fun _ => c)=c := by
  simp [mean,ENNReal.tsum_mul_right]

theorem terminal (S : State → PMF State) (V : State → ℝ≥0∞) (I : State → Prop)
    (closed : ∀ s,I s → ∀ t∈(S s).support,I t)
    (absorbs : ∀ s,I s → ∀ t∈(S s).support,busy t ≤ busy s)
    (drift : ∀ s,I s → busy s+mean (S s) V ≤ V s)
    (K : ℕ) (s : State) (hs : I s) : K*mean (iterate S K s) busy ≤ V s := by
  have monotone (k : ℕ) : ∀ s,I s → mean (iterate S k s) busy ≤ busy s := by
    induction k with
    | zero => intro s _;rw [iterate,mean_pure]
    | succ k ih =>
      intro s hs;rw [iterate,mean_bind,←mean_const (S s) (busy s)]
      exact mean_mono _ _ _ fun t ht => (ih t (closed s hs t ht)).trans (absorbs s hs t ht)
  have full (k : ℕ) : ∀ s,I s → k*mean (iterate S k s) busy + mean (iterate S k s) V ≤ V s := by
    induction k with
    | zero => intro s _;simp [iterate,mean_pure]
    | succ k ih =>
      intro s hs
      have paid : mean (S s) (fun t => k*mean (iterate S k t) busy+mean (iterate S k t) V) ≤ mean (S s) V :=
        mean_mono _ _ _ fun t ht => ih t (closed s hs t ht)
      rw [mean_add,mean_scale] at paid
      have b := monotone (k+1) s hs
      rw [iterate,mean_bind] at b
      rw [iterate,mean_bind,mean_bind,Nat.cast_succ,add_mul,one_mul,add_right_comm]
      calc _ = mean (S s) (fun t => mean (iterate S k t) busy) +
            (k*mean (S s) (fun t => mean (iterate S k t) busy)+mean (S s) (fun t => mean (iterate S k t) V)) := by ac_rfl
           _ ≤ _ := (add_le_add b paid).trans (drift s hs)
  exact (le_self_add).trans (full K s hs)

theorem machine_cutoff (B j a K : ℕ) (R : Machine) (positive : 0<B) (trial : Wd → PMF (Bool × Wd))
    (run : ∀ w,R.run w=(trial w).map (fun p => p.1::p.2))
    (width : ∀ w,∀ p∈(trial w).support,p.2.length=a) (s : State) (hs : Fits B j a s)
    (V : State → ℝ≥0∞) (drift : ∀ t,Fits B j a t → busy t+mean (step j a trial t) V ≤ V t) :
    K*mean ((machine B j a K R).run (framed s)) (fun w => busy (decode (encodeTuple [w]))) ≤ V s := by
  rw [law B j a K R positive trial run width s hs]
  simp only [mean,Probability.PMF.tsum_map_mul]
  change K*mean (iterate _ K s) (fun t => busy (decode (framed t))) ≤ _
  simp only [decode_framed]
  apply terminal _ V (Fits B j a) _ _ drift K s hs
  · intro t ht y hy
    rw [step,PMF.mem_support_map_iff] at hy
    obtain ⟨p,hp,rfl⟩ := hy
    exact fits_next B j a positive t ht _ _ (width _ p hp)
  · intro t ht y hy
    rw [step,PMF.mem_support_map_iff] at hy
    obtain ⟨p,_,rfl⟩ := hy
    cases mode : t.flags.headD false
    · simp only [next,mode,Bool.false_and,ite_false];exact le_rfl
    · unfold busy;rw [mode];split <;> simp
end Foundations.SigmaReplayCutoff
