import Definitions.Def_Foundations_BonehBoyenPolynomialOracle
import CslibFrontier.Probability.KWiseIndependent.Polynomial
import CslibFrontier.Probability.KWiseIndependent.Coupling

/-! # Adaptive interpolation hybrid for the strong signature
A capped adaptive scalar oracle logs its accepted query arguments. For each
fixed final log, the probability of that transcript depends solely on the
function values at the arguments in the log. Interpolation makes those values
exactly uniform even though the adversary chose its queries adaptively.
-/
namespace Foundations.BonehBoyen.AdaptivePolynomial
open SigabaNeo Cslib Cslib.Probability
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
abbrev Reply (F : Type) := fun _ : F => F

noncomputable def lookup (k : ℕ) (f : F → F) (x : F) (l : List F) : PMF (F × List F) :=
  if l.length<k then PMF.pure (f x,x::l) else PMF.pure (0,l)

/-- Lift any monotone journal invariant through all adaptive calls. -/
private theorem invariant {α : Type} (k : ℕ) (f : F → F) (P : ProbOracleComp (Reply F) α)
    (J : List F → Prop) (keep : ∀ x l, l.length<k → J l → J (x::l))
    (l : List F) (hl : J l) (z : α × List F)
    (hz : z ∈ (ProbOracleComp.runWith (lookup k f) P l).support) : J z.2 := by
  apply ProbOracleComp.runWith_invariant (lookup k f) J _ P l hl z.1 z.2 hz
  intro q l hj r l' h
  by_cases cap : l.length<k
  · obtain ⟨_,rfl⟩ := Prod.mk.inj (by simpa [lookup,cap] using h : (r,l')=(f q,q::l))
    exact keep q l cap hj
  · obtain ⟨_,rfl⟩ := Prod.mk.inj (by simpa [lookup,cap] using h : (r,l')=(0,l))
    exact hj

theorem locality {α : Type} (k : ℕ) (f g : F → F) (P : ProbOracleComp (Reply F) α)
    (l : List F) (z : α × List F) (h : ∀ x ∈ z.2, f x=g x) :
    (ProbOracleComp.runWith (lookup k f) P l) z=(ProbOracleComp.runWith (lookup k g) P l) z := by
  induction P using ProbOracleComp.induction generalizing l with
  | pure => rfl
  | sample_bind n k ih =>
    simp only [ProbOracleComp.runWith_sample_bind,PMF.bind_apply]
    exact tsum_congr fun i => congrArg _ (ih i l)
  | query_bind q cont ih =>
    simp only [ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query]
    by_cases cap : l.length<k
    · simp only [lookup,ite_eq_left cap,PMF.pure_bind]
      by_cases mem : q ∈ z.2
      · rw [h q mem];exact ih _ _
      · have zero (v : F → F) :
            (ProbOracleComp.runWith (lookup k v) (cont (v q)) (q::l)) z=0 := by
          apply (PMF.apply_eq_zero_iff ..).mpr
          intro hz
          exact mem (invariant k v _ (fun l => q∈l) (fun _ _ _ h => List.mem_cons_of_mem _ h)
            _ (List.mem_cons_self ..) z hz)
        rw [zero,zero]
    · simp only [lookup,ite_eq_right cap,PMF.pure_bind];exact ih _ _

theorem horner (k : ℕ) (cs : Fin k → F) (x : F) :
    evalPoly x (List.ofFn cs)=polynomialHash cs x := by
  induction k with
  | zero => simp [polynomialHash,evalPoly]
  | succ k ih =>
    rw [List.ofFn_succ,evalPoly,ih]
    simp only [polynomialHash]
    conv_rhs => rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero,pow_zero,mul_one,Fin.val_succ,pow_succ]
    rw [Finset.mul_sum]
    congr 1;apply Finset.sum_congr rfl;intro j _;ring

theorem adaptive {α : Type} (k : ℕ) (P : ProbOracleComp (Reply F) α) :
    (Probability.PMF.uniformOfFintype (Fin k → F)).bind (fun cs =>
      ProbOracleComp.runWith (lookup k (fun x => evalPoly x (List.ofFn cs))) P []) =
    (Probability.PMF.uniformOfFintype (F → F)).bind (fun f => ProbOracleComp.runWith (lookup k f) P []) := by
  classical
  simp only [horner]
  apply PMF.ext
  intro z
  let T := z.2.toFinset
  let extend (y : T → F) := fun x => if hx : x∈T then y ⟨x,hx⟩ else 0
  let weight (y : T → F) := (ProbOracleComp.runWith (lookup k (extend y)) P []) z
  have loc (f : F → F) : (ProbOracleComp.runWith (lookup k f) P []) z=weight (T.restrict f) :=
    locality k _ _ _ [] z (fun x hx => by simp [extend,T,hx,Finset.restrict])
  by_cases cap : z.2.length≤k
  · have card : T.card≤k := (List.toFinset_card_le _).trans cap
    have uniform : (Probability.PMF.uniformOfFintype (Fin k → F)).map
        (fun cs => T.restrict (polynomialHash cs)) = Probability.PMF.uniformOfFintype (T → F) :=
      uniformOfFintype_map_of_isKWise ((isKWiseIndependentHash_polynomialHash k).comp Subtype.val_injective)
        (by simpa using card)
    have eq := uniform.trans (Probability.PMF.uniformOfFintype_pi_map_restrict (π:=fun _ : F => F) T).symm
    rw [PMF.bind_apply,PMF.bind_apply]
    simp_rw [loc]
    rw [← NumberKit.tsum_map_mul _ _ weight,eq,NumberKit.tsum_map_mul]
  · have zero (f : F → F) : (ProbOracleComp.runWith (lookup k f) P []) z=0 := by
      apply (PMF.apply_eq_zero_iff ..).mpr
      exact fun hz => cap (invariant k f _ (fun l => l.length≤k)
        (fun _ l h _ => by simp;omega) [] (by simp) z hz)
    simp [PMF.bind_apply,zero]

end Foundations.BonehBoyen.AdaptivePolynomial
