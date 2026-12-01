import Definitions.Def_Foundations_BLSOnlineReduction
import Definitions.Def_Foundations_BLSSamplerLaw

/-! # Multiplicative bounded-sampling loss for the adaptive private BLS table -/
namespace Foundations.BLSOnlineLoss
open SigabaNeo Cslib ROM Pairing BLSGroupROM BLSOnlineReduction
open scoped ENNReal

def Dominates {T : Type} (r : ℝ≥0∞) (D E : PMF T) := ∀ x, r*D x ≤ E x

theorem same {T : Type} (r : ℝ≥0∞) (hr : r≤1) (D : PMF T) : Dominates r D D := by
  intro x
  simpa using mul_le_mul' hr (le_refl (D x))

theorem bind {T U : Type} {r s : ℝ≥0∞} {D E : PMF T} {F G : T → PMF U}
    (hd : Dominates r D E) (hf : ∀ x, Dominates s (F x) (G x)) :
    Dominates (r*s) (D.bind F) (E.bind G) := by
  intro y
  rw [PMF.bind_apply,PMF.bind_apply,← ENNReal.tsum_mul_left]
  apply tsum_le_tsum
  intro x
  calc _ = (r*D x)*(s*F x y) := by ac_rfl
       _ ≤ _ := mul_le_mul' (hd x) (hf x y)

theorem map {T U : Type} {r : ℝ≥0∞} {D E : PMF T} (hd : Dominates r D E) (f : T → U) :
    Dominates r (D.map f) (E.map f) := by
  simpa only [mul_one,PMF.map,Function.comp_def] using bind hd (fun x => same 1 le_rfl (PMF.pure (f x)))

theorem interpret {K T S : Type} {spec : OracleSpec K} (r : ℝ≥0∞) (hr : r≤1)
    (cost : K → ℕ) (F G : (k : K) → StateT S PMF (spec k))
    (hstep : ∀ k s, Dominates (r^cost k) (F k s) (G k s))
    {C : OracleComp spec T} {n : ℕ} (h : C.IsCostBounded cost n) (s : S) :
    Dominates (r^n) ((OracleComp.interpret F C).run s) ((OracleComp.interpret G C).run s) := by
  induction h generalizing s with
  | pure a n =>
    rw [OracleComp.run_interpret_pure,OracleComp.run_interpret_pure]
    exact same _ (pow_le_one₀ zero_le hr) _
  | liftBind k c n _ ih =>
    simp only [OracleComp.run_interpret_bind,OracleComp.run_interpret_query,
      Probability.PMF.monad_bind_eq_bind,pow_add,mul_comm (r^n)]
    exact bind (hstep k s) (fun x => ih x.1 x.2)

theorem cache {K V : Type} [DecidableEq K] {D E : PMF V}
    {r : ℝ≥0∞} (hr : r≤1) (h : Dominates r D E) (k : K) (s : List (K × V)) :
    Dominates r (memoize (fun _ : K => D) k s) (memoize (fun _ : K => E) k s) := by
  cases hit : s.lookup k with
  | some v => simp only [memoize,hit]; exact same _ hr _
  | none => simp only [memoize,hit]; exact map h (fun x => (x,(k,x)::s))

theorem online {I : Type} [Fintype I] [DecidableEq I] (P : Certified.Params) (code : I ↪ Word)
    (Q : ℕ) (A : Machine 2) (u v : BasePoint) (pk : Word) {r : ℝ≥0∞}
    (hr : r ≤ 1) (D : PMF (Entry P)) (hd : Dominates r (privateLaw P (BLSMarking.coin Q)) D) :
    Dominates (r^(A.time+1)) (BLSReference.solver P code Q A u v pk) (solve P code D Q A u v pk) := by
  rw [←exact_law,solve,solve]
  apply map
  apply interpret r hr _ _ _ _ (calls P code Q A u v pk)
  rintro (k|i) s
  · exact same _ (by simp) _
  · simpa only [Sum.elim_inr,pow_one,OracleComp.sumHandler] using cache hr hd i s

end Foundations.BLSOnlineLoss
