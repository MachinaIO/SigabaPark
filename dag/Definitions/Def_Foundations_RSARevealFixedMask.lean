import Definitions.Def_Foundations_RSARevealBounded

/-! # Fixing a single RSA reveal mask before key and challenge sampling
The bounded retry experiment averages over digits in Fin (Q+1). A single
Boolean mask achieves the same lower bound after averaging over keys, client
coins and challenges. Its representation uses one bit per reveal slot. -/
namespace Foundations.RSARevealFixedMask
open RevealInversion RSARevealRange RSARevealResidues RSARevealExperiment RSARevealMask RSARevealTableLaw RSARevealKeyGame
open scoped BigOperators
variable {I R : Type} [Fintype I] [DecidableEq I] [Fintype R] [Nonempty R]

noncomputable def fixed {n : ℕ} [NeZero n] (e b T : ℕ) (hb : b<n) (A : Strategy I (Z n) (Z n)) (t : ℕ)
    (y : Z n) (m : I → Bool) : ℝ := by
  classical
  exact if h : IsUnit y then ∑ z : Accepted e b hb h.unit m,
    ((sampled e b T hb h.unit m) (some z)).toReal * score e A t y m z.val
    else if (ThresholdRSAThreeResidues.publicRoot e y)^e=y then 1 else 0

noncomputable def avg {X : Type} [Fintype X] (f : X → ℝ) := (∑ i,f i) / Fintype.card X
theorem commute {X Y : Type} [Fintype X] [Fintype Y] (f : X → Y → ℝ) :
    avg (fun x => avg (f x)) = avg (fun y => avg (fun x => f x y)) := by
  simp only [avg,←Finset.sum_div]
  rw [Finset.sum_comm];ring
theorem mixed {n : ℕ} [NeZero n] (Q e b T : ℕ) (hb : b<n) (A : Strategy I (Z n) (Z n)) (t : ℕ) (y : Z n) :
    RSARevealBounded.finiteSingle Q e b T hb A t y=avg (fun u => fixed e b T hb A t y (flag Q u)) := by
  classical
  by_cases h : IsUnit y
  · simp [RSARevealBounded.finiteSingle,fixed,avg,h]
  · by_cases eq : (ThresholdRSAThreeResidues.publicRoot e y)^e=y <;> simp [RSARevealBounded.finiteSingle,fixed,avg,h,eq] <;> first | exact (div_self (by positivity)).symm | ring

noncomputable def rate (l e : ℕ) (hl : 0<l) (t T : ℕ) (A : Driver I R) (m : I → Bool) :=
  avg (fun k : Pair l e => avg (fun r : R => avg (fun y : Z (modulus k) =>
    fixed (n:=modulus k) e (bound l) T (widths hl k.2).1 (A (modulus k) r) t y m)))

theorem best {X : Type} [Fintype X] [Nonempty X] (f : X → ℝ) : ∃ x, avg f ≤ f x := by
  classical
  obtain ⟨x,_,h⟩:=Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  refine ⟨x,(div_le_iff₀ (Nat.cast_pos.mpr (Fintype.card_pos (α:=X)))).mpr ?_⟩
  calc ∑ i,f i ≤ ∑ _i : X,f x := Finset.sum_le_sum h
       _ = _ := by simp [mul_comm]

theorem security {I R : Type} [Fintype I] [DecidableEq I] [Fintype R] [Nonempty R]
    (l e Q t T : ℕ) (hl : 0<l) (hepos : 0<e) (hkeys : (RSA.primePairs l e).Nonempty)
    (A : Driver I R) (budget : ∀ (k : Pair l e) (r : R) (xs : Roots I e (targets hl k)) i v log,
      run (A (modulus k) r) (fun j => (xs.val j)^e) (fun j => some (xs.val j)) t []=some ((i,v),log) →
        (log.map Prod.fst).toFinset.card≤Q) :
    ∃ m : I → Bool, avg (fun k : Pair l e => avg (realRate l e hl t A k)) ≤
      2.72*(Q+1)*(rate l e hl t T A m + Fintype.card I*(3/4:ℝ)^T) := by
  classical
  have combine (f : Pair l e → R → ℝ) :
      avg (fun k => avg (f k))=(∑ k,∑ r,f k r)/((RSA.primePairs l e).card*Fintype.card R:ℝ) := by
    simp only [avg,←Finset.sum_div,div_div,Fintype.card_coe];ring
  have mixedRate (k : Pair l e) (r : R) :
      RSARevealBounded.rate l e hl t Q T A k r=avg (fun u => avg (fun y : Z (modulus k) =>
        fixed (n:=modulus k) e (bound l) T (widths hl k.2).1 (A (modulus k) r) t y (flag Q u))) := by
    rw [←commute];unfold RSARevealBounded.rate
    change _=(∑ y : Z (modulus k),avg (fun u => fixed (n:=modulus k) e (bound l) T _ _ t y (flag Q u))) / Fintype.card (Z (modulus k))
    rw [ZMod.card];congr 1
    exact Finset.sum_congr rfl (fun y _ => mixed (n:=modulus k) Q e (bound l) T _ _ t y)
  have total : avg (fun k : Pair l e => avg (RSARevealBounded.rate l e hl t Q T A k))=
      avg (fun u => rate l e hl t T A (flag Q u)) := by
    unfold rate
    conv_lhs => enter [1,k,1,r];rw [mixedRate]
    conv_lhs => enter [1,k];rw [commute]
    exact commute _
  obtain ⟨u,hu⟩:=best (fun u => rate l e hl t T A (flag Q u))
  refine ⟨flag Q u,?_⟩
  have h:=RSARevealBounded.keys l e Q t T hl hepos hkeys A budget
  rw [←combine,←combine,total] at h
  exact h.trans (mul_le_mul_of_nonneg_left (add_le_add_left hu _) (by positivity))
end Foundations.RSARevealFixedMask
