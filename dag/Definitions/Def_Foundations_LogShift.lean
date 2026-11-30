import Definitions.Def_Foundations_DLog
import Definitions.Def_Foundations_DH_Machines
import CslibFrontier.Languages.Probabilistic.UniformNat
import CslibFrontier.Probability.StatisticalDistance.TotalVariation

/-! # Fair-bit error in discrete-log random self-reduction (Theorem 10.2, pp. 411–412)
The fixed group's group elements and exponents use the Foundations encodings.
An unrolled T-bit random shift incurs at most q/2^T variation from perfect
uniformity. The verifier checks the scalar's encoding and exponentiation before
subtracting the shift. Invalid guesses produce the failure result.
-/
namespace Foundations.LogShift
open SigabaNeo SigabaNeo.Lattices.Algo Cslib Cslib.Probability
open scoped ENNReal Cslib.Probability.PMF

def word (G : DLog.GroupDesc) [NeZero G.q] (a : ZMod G.q) := G.encScalar a.val
def elt (G : DLog.GroupDesc) [NeZero G.q] (a : ZMod G.q) := G.elt a.val

theorem read_word (G : DLog.GroupDesc) [NeZero G.q] (a : ZMod G.q) :
    val (word G a) = a.val := by
  rw [word,DLog.GroupDesc.encScalar,DHM.bitsLE_eq_toBits,ModArith.toBits_lt_val]
  exact (ZMod.val_lt a).trans (Nat.lt_log2_self)

def check (G : DLog.GroupDesc) [NeZero G.q] (shift : ZMod G.q) (u response : List Bool) :
    Option (ZMod G.q) :=
  let b : ZMod G.q := val response
  if response = word G b ∧ elt G b = u then some (b-shift) else none

theorem checked (G : DLog.GroupDesc) [NeZero G.q] (hG : Function.Injective (elt G))
    (a s : ZMod G.q) (w : List Bool) :
    check G s (elt G (a+s)) w = if w = word G (a+s) then some a else none := by
  by_cases h : w = word G (a+s)
  · subst w; simp [check,read_word,ZMod.natCast_zmod_val]
  · have hn : ¬ (w = word G (val w : ZMod G.q) ∧ elt G (val w : ZMod G.q) = elt G (a+s)) :=
      fun hh => h (hh.1.trans (congrArg (word G) (hG hh.2)))
    simp [check,h,hn]

noncomputable def shifts (T q : ℕ) := (ProbComp.eval (ProbComp.sampleModNat T q)).map (Nat.cast : ℕ → ZMod q)

noncomputable def run (G : DLog.GroupDesc) [NeZero G.q] (A : Machine) (a : ZMod G.q)
    (law : PMF (ZMod G.q)) :=
  law.bind fun s => (A.run (elt G (a+s))).map (check G s (elt G (a+s)))

noncomputable def trials (G : DLog.GroupDesc) [NeZero G.q] (A : Machine) (b : ZMod G.q) :=
  (A.run (elt G b)).map fun w => decide (w = word G b)

noncomputable def reference (G : DLog.GroupDesc) [NeZero G.q] (A : Machine) :=
  (Probability.PMF.uniformOfFintype (ZMod G.q)).bind (trials G A)

theorem exact (G : DLog.GroupDesc) [NeZero G.q] (hG : Function.Injective (elt G))
    (A : Machine) (a : ZMod G.q) :
    ((run G A a (Probability.PMF.uniformOfFintype _)).map (fun r => decide (r = some a))) =
      reference G A := by
  let E : ZMod G.q ≃ ZMod G.q := Equiv.addLeft a
  have h := Probability.PMF.uniformOfFintype_map_equiv E
  unfold reference
  conv_rhs => rw [← h,PMF.bind_map]
  rw [run,PMF.map_bind]
  congr 1;funext s
  rw [PMF.map_comp]
  apply congrArg (fun g => (A.run (elt G (a+s))).map g)
  funext w; by_cases hw : w = word G (a+s) <;> simp [Function.comp_def,checked G hG,hw,E]

theorem verified (G : DLog.GroupDesc) [NeZero G.q] (hG : Function.Injective (elt G)) (A : Machine)
    (a : ZMod G.q) (law : PMF (ZMod G.q)) (z : Option (ZMod G.q)) (hz : z ∈ (run G A a law).support) :
    z = none ∨ z = some a := by
  obtain ⟨s,_,hh⟩ := (PMF.mem_support_bind_iff ..).mp hz
  obtain ⟨w,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hh
  rw [checked G hG]
  split <;> simp

theorem dyadic (T : ℕ) (G : DLog.GroupDesc) [NeZero G.q] (hG : Function.Injective (elt G))
    (A : Machine) (a : ZMod G.q) :
    |prob ((run G A a (shifts T G.q)).map (fun r => decide (r = some a))) (· = true) -
      prob (reference G A) (· = true)| ≤ (G.q : ℝ)/2^T := by
  have h := closeTo_of_dist_le_ofReal (ProbComp.dist_map_natCast_eval_sampleModNat_le T G.q)
  have h' := (h.bind_left (fun s => (A.run (elt G (a+s))).map (check G s (elt G (a+s))))).map
    (fun r => decide (r = some a))
  rw [← exact G hG A a]
  exact CloseTo.abs_toReal_sub_le (by positivity) h' {b | b = true}

end Foundations.LogShift
