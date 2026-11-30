import Definitions.Def_Foundations_MerklePuzzleFullRecovery

/-! # Collision probability for public ideal-cipher columns

Across distinct key coordinates, evaluations on any two fixed blocks have
collision probability at most the reciprocal of the block-space size. The
bound is proved in the complete protocol sample space without conditioning
on an implementation of the cipher.
-/
namespace Foundations.MerklePuzzleColumnCollision
open MerklePuzzleSecretView MerklePuzzleGuessBound MerklePuzzleTranscript Cslib.Probability
variable {I K M : Type} [Fintype I] [DecidableEq I] [Fintype K] [Fintype M] [DecidableEq K] [DecidableEq M]
  [Nonempty K] [Nonempty M]

def change (k : K) (e : Equiv.Perm M) : Equiv.Perm (Sample K M I) where
  toFun s := ((fun t => if t=k then (s.1.1 t).trans e else s.1.1 t,s.1.2),s.2)
  invFun s := ((fun t => if t=k then (s.1.1 t).trans e.symm else s.1.1 t,s.1.2),s.2)
  left_inv s := by
    refine Prod.ext (Prod.ext ?_ rfl) rfl
    funext t; ext m; by_cases h : t=k <;> simp [h]
  right_inv s := by
    refine Prod.ext (Prod.ext ?_ rfl) rfl
    funext t; ext m; by_cases h : t=k <;> simp [h]

theorem collision (a b : K) (ne : a≠b) (x y : M) :
    let D := PMF.uniformOfFintype (Sample K M I)
    D.toOuterMeasure {s | s.1.1 a x=s.1.1 b y} ≤ 1/(Fintype.card M : ENNReal) := by
  classical
  intro D
  apply (ENNReal.le_div_iff_mul_le (.inl (by exact_mod_cast Fintype.card_ne_zero)) (.inl (by simp))).2
  rw [mul_comm]
  apply average D (fun s => s.1.1 b y)
  intro v
  have eq : {s : Sample K M I | s.1.1 b y=v ∧ s.1.1 a x=s.1.1 b y} =
      {s | s.1.1 b y=v ∧ s.1.1 a x=v} := by ext s; simp only [Set.mem_setOf_eq]; aesop
  rw [eq,←Finset.card_univ]
  apply sum_fibres_le
  intro w _
  let e := Equiv.swap v w
  let f := change (I:=I) a e
  have law : D.map f=D := PMF.uniformOfFintype_map_equiv f
  conv_rhs => rw [←law,_root_.PMF.toOuterMeasure_map_apply]
  apply congrArg D.toOuterMeasure
  ext s
  change (_=v ∧ _=v) ↔ ((f s).1.1 b y=v ∧ (f s).1.1 a x=w)
  simp only [f,change,Equiv.coe_fn_mk,if_neg ne.symm,ite_true,Equiv.trans_apply]
  rw [←e.apply_symm_apply w,Equiv.apply_eq_iff_eq]; simp [e]

def Good (zero : M) (label : I → M) (s : Sample K M I) :=
  ∀ a b : K, ∀ i j : Option I, a≠b →
    s.1.1 a (i.elim zero label) ≠ s.1.1 b (j.elim zero label)

theorem collisions (zero : M) (label : I → M) :
    let D := PMF.uniformOfFintype (Sample K M I)
    D.toOuterMeasure {s | ¬Good zero label s} ≤
      (Fintype.card K : ENNReal)^2 * (Fintype.card I+1 : ENNReal)^2 / (Fintype.card M : ENNReal) := by
  classical
  intro D
  let E (u : K × K × Option I × Option I) : Set (Sample K M I) :=
    {s | u.1≠u.2.1 ∧ s.1.1 u.1 (u.2.2.1.elim zero label)=s.1.1 u.2.1 (u.2.2.2.elim zero label)}
  have sub : {s : Sample K M I | ¬Good zero label s} ⊆ ⋃ u,E u := by
    intro s hs; change ¬∀ a b i j, _ → _ at hs
    push Not at hs
    obtain ⟨a,b,i,j,ne,eq⟩ := hs
    exact Set.mem_iUnion.mpr ⟨(a,b,i,j),ne,eq⟩
  have each (u) : D.toOuterMeasure (E u) ≤ 1/(Fintype.card M : ENNReal) := by
    by_cases h : u.1=u.2.1
    · simp [E,h]
    · exact (D.toOuterMeasure.mono (show E u ⊆ {s | s.1.1 u.1 (u.2.2.1.elim zero label)=s.1.1 u.2.1 (u.2.2.2.elim zero label)} from fun _ hw => hw.2)).trans (collision u.1 u.2.1 h _ _)
  calc
    _ ≤ ∑ u, D.toOuterMeasure (E u) := (D.toOuterMeasure.mono sub).trans (MeasureTheory.measure_iUnion_fintype_le D.toOuterMeasure E)
    _ ≤ ∑ _u : K × K × Option I × Option I, 1/(Fintype.card M : ENNReal) := Finset.sum_le_sum (fun u _ => each u)
    _ = _ := by simp [Fintype.card_prod,Fintype.card_option,div_eq_mul_inv];ring

end Foundations.MerklePuzzleColumnCollision
