import Definitions.Def_Foundations_NonceTerminalWire
import Definitions.Def_Foundations_NonceRouteWorkspace
import Definitions.Def_Foundations_NonceRouteExchange
import Definitions.Def_Foundations_ThresholdOracleClock

namespace Foundations.NonceTerminalLocal
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing GGMHM GlueP NonceSealTape

noncomputable def wrap (n : ℕ) := boundedM (frmL 41 (width n) [0,1]) n

theorem wrap_run (n : ℕ) (w : W) (hw : w.length≤n) :
    (wrap n).run w = PMF.pure (encodeTuple [w,[]]) := by
  rw [wrap,run_boundedM _ (lf_frmL ..) (cf_frmL ..),List.take_of_length_le (by omega)]
  congr 1
  rw [run_frmL_full 41 (width n) [0,1] _ (by decide) (by decide) (by
    intro i hi; simp at hi; rcases hi with rfl|rfl <;> simp [inputStore,width] <;> omega)]
  simp [inputStore]

def rawCost (n : ℕ) := (KM+6*3^42*65*241)*(64*(width n+1))^2
theorem wrap_cost (n : ℕ) : (wrap n).cost ≤ rawCost n := by
  apply (cost_boundedM_le _ (lf_frmL ..) _).trans
  apply Nat.mul_le_mul_left; apply Nat.pow_le_pow_left
  simp [pcount_frmL,width]; omega

noncomputable def localM (n : ℕ) (F : Machine) :=
  (NonceTerminalWire.unpackM n).andThenLin (F.andThenLin (wrap n))
theorem local_run (n : ℕ) (F : Machine) (q : W) (hq : q.length≤n) (ht : F.time≤n) :
    (localM n F).run (encodeTuple [[],q]) = (F.run q).map fun w => encodeTuple [w,[]] := by
  rw [localM,Machine.run_andThenLin,NonceTerminalWire.unpack_law n [] q (by simp) hq,PMF.pure_bind,
    Machine.run_andThenLin,← PMF.bind_pure_comp]
  apply Cslib.Probability.PMF.bind_congr_on_support
  intro w hw
  exact wrap_run _ _ ((ElGamalM.length_le_time_of_mem F q w hw).trans ht)

def localBudget (n f : ℕ) := 500000*glueBudget n*(500000*f*rawCost n)
theorem local_cost (n : ℕ) (F : Machine) : (localM n F).cost ≤ localBudget n F.cost :=
  (Machine.cost_andThenLin_le_mul ..).trans (Nat.mul_le_mul
    (Nat.mul_le_mul_left _ (NonceTerminalWire.unpack_cost _))
    ((Machine.cost_andThenLin_le_mul ..).trans (Nat.mul_le_mul_left _ (wrap_cost n))))

end Foundations.NonceTerminalLocal
