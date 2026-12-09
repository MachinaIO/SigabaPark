import Definitions.Def_Foundations_BLSAggregateOnline
import Definitions.Def_Foundations_BLSAggregateCalls
import Definitions.Def_Foundations_BLSBoundedReduction

/-! # Bounded-sample aggregate solver on the actual co-CDH challenge -/
namespace Foundations.BLSAggregateBounded
open SigabaNeo Cslib ROM Pairing BLSGroupROM BLSArithmetic BLSSimulation BLSAggregateROM
open BLSOnlineLoss BLSAggregateOnline
open BLSBoundedReduction (keep keep_le entries local_mass)
variable {I : Type} [Fintype I] [DecidableEq I] (P : Certified.Params) (code : I ↪ Word)

theorem mass (pop : Bool) (Q N t : ℕ) (pk : Key P) (u v : BasePoint)
    (A : Machine (if pop then 3 else 2)) (T : Transfer P) :
    Dominates ((keep t*keep t)^(1+(A.time*2+3*N))) (BLSAggregateBound.solver P code pop Q N T A pk u v)
      (solve P code (entries P Q t) pop Q N pk u v A T) := by
  rw [←exact_law,solve,solve,←mul_one ((keep t*keep t)^_)]
  apply bind _ (fun _ => same 1 le_rfl _)
  apply map
  have hr := mul_le_one₀ (keep_le t) zero_le (keep_le t)
  apply interpret _ hr _ _ _ _ (BLSAggregateClient.calls P code pop Q N pk u v A)
  rintro (n|i) s
  · exact same _ (by simp) _
  · simp only [Sum.elim_inr,pow_one,OracleComp.sumHandler]
    cases hit : s.lookup i with
    | some z => simp only [memoize,hit]; exact same _ hr _
    | none => simp only [memoize,hit]; exact map (local_mass P Q t) _

noncomputable def onInput (pop : Bool) (Q N t : ℕ) (T : Transfer P) (A : Machine (if pop then 3 else 2))
    (w : Word) : PMF Word :=
  let n := 2*P.val.curve.width+1
  let k := 4*P.val.curve.width+1
  match readKey P ((w.drop n).take k) with
  | none => PMF.pure []
  | some pk => solve P code (entries P Q t) pop Q N pk (BLSExtraction.readPoint P (w.take n))
      (BLSExtraction.readPoint P (w.drop (n+k))) A T

open Classical in
noncomputable def success (pop : Bool) (Q N t : ℕ) (T : Transfer P) (A : Machine (if pop then 3 else 2)) :=
  (coCDHLaw P.val).bind fun (w,S) => (onInput P code pop Q N t T A w).map fun v => decide (v∈S)

theorem bounded (pop : Bool) (Q N t : ℕ) (T : Transfer P) (hn : N<P.val.q) (A : Machine (if pop then 3 else 2)) :
    ((keep t*keep t)^(1+(A.time*2+3*N))).toReal * prob (experiment P code pop Q N A) (BLSMarking.eligible Q) ≤
      2.72*((Q:ℝ)+1)*((success P code pop Q N t T A) true).toReal := by
  classical
  let r := (keep t*keep t)^(1+(A.time*2+3*N))
  have h : Dominates r (BLSAggregateBound.success P code pop Q N T A) (success P code pop Q N t T A) := by
    unfold BLSAggregateBound.success success
    rw [←one_mul r]
    apply bind (same 1 le_rfl _)
    rintro ⟨w,S⟩
    apply map
    unfold BLSAggregateBound.onInput onInput
    dsimp only
    cases readKey P ((w.drop (2*P.val.curve.width+1)).take (4*P.val.curve.width+1))
    · exact same _ (pow_le_one₀ zero_le (mul_le_one₀ (keep_le t) zero_le (keep_le t))) _
    · exact mass P code pop Q N t _ _ _ A T
  have hr := ENNReal.toReal_mono (PMF.apply_ne_top _ _) (h true)
  rw [ENNReal.toReal_mul] at hr
  calc
    _ ≤ r.toReal*(2.72*((Q:ℝ)+1)*((BLSAggregateBound.success P code pop Q N T A) true).toReal) :=
      mul_le_mul_of_nonneg_left (BLSAggregateBound.bound P code pop Q N T hn A) ENNReal.toReal_nonneg
    _ = (2.72*((Q:ℝ)+1))*(r.toReal*((BLSAggregateBound.success P code pop Q N T A) true).toReal) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hr (by positivity)

theorem finite (pop : Bool) (Q N : ℕ) (T : Transfer P) (hn : N<P.val.q) (A : Machine (if pop then 3 else 2)) :
    prob (experiment P code pop Q N A) (BLSMarking.eligible Q) ≤
      2.721*((Q:ℝ)+1)*((success P code pop Q N (BLSBoundedReduction.precision (A.time*2+3*N)) T A) true).toReal := by
  let n := A.time*2+3*N
  have h := bounded P code pop Q N (BLSBoundedReduction.precision n) T hn A
  rw [Nat.add_comm 1] at h
  have lower := mul_le_mul_of_nonneg_right (BLSBoundedReduction.survival n)
    (show 0 ≤ prob (experiment P code pop Q N A) (BLSMarking.eligible Q) from ENNReal.toReal_nonneg)
  have hn' : 0 ≤ ((Q:ℝ)+1)*((success P code pop Q N (BLSBoundedReduction.precision n) T A) true).toReal := by positivity
  linarith only [lower.trans h,hn']

end Foundations.BLSAggregateBounded
