import Definitions.Def_Foundations_TripleIdealCipherAdaptiveAtoms
import Definitions.Def_Foundations_TripleIdealCipherTwisted
import Definitions.Def_Foundations_TripleIdealCipherHeavy

/-! The three possible starting layers give three fixed transforms. Rotating
the independently sampled key triple preserves its distribution. -/
namespace Foundations.TripleIdealCipher.Rotations
open PermutationDomains Frozen PartialMatch Observed AdaptiveAtoms Twisted Heavy Cslib.Probability.PMF
variable {K X : Type} [DecidableEq K] [DecidableEq X]
def triple (ks : Fin 3 → K) : Keys K := (ks 0,ks 1,ks 2)
def shift : Keys K ≃ Keys K :=
  ⟨fun s => (s.2.1,s.2.2,s.1),fun s => (s.2.2,s.1,s.2.1),fun _ => rfl,fun _ => rfl⟩
def permute (i : Fin 3) : Keys K ≃ Keys K := if i=0 then Equiv.refl _ else if i=1 then shift else shift.trans shift
theorem cyclic (ks : Fin 3 → K) (i : Fin 3) :
    permute i (triple ks) = (ks i,ks (rotate i),ks (rotate (rotate i))) := by
  fin_cases i <;> rfl

def anyPath (S : Equiv.Perm X) (ks : Keys K) (t : List (Entry (Option K) X)) :=
  ∃ i : Fin 3, path (finish S i).symm (finish S (rotate i)) (permute i ks) (publicOnly t)

theorem detected [Fintype X] [Nonempty X] (ks : Fin 3 ↪ K) (S : Equiv.Perm X)
    (t : List (Entry (Option K) X)) : threePath (records ks S t) → anyPath S (triple ks) t := by
  rintro ⟨i,x,y,z,w,h₁,h₂,h₃⟩
  have pub (j : K) (v u : X) (h : (some j,v,u) ∈ t) : (j,v,u) ∈ publicOnly t :=
    List.mem_filterMap.mpr ⟨(some j,v,u),h,rfl⟩
  refine ⟨i,?_⟩
  rw [cyclic]
  refine ⟨x,finish S i y,z,finish S (rotate (rotate i)) w, pub _ _ _ ((AdaptiveAtoms.mem ..).mp h₁),?_,
    pub _ _ _ ((AdaptiveAtoms.mem ..).mp h₃)⟩
  simpa using pub _ _ _ ((AdaptiveAtoms.mem ..).mp h₂)

theorem count [Fintype X] [Nonempty X] (ks : Fin 3 ↪ K) (S : Equiv.Perm X)
    (t : List (Entry (Option K) X)) :
    ∑ i, (records ks S t i).card ≤ hits (triple ks) (publicOnly t) := by
  induction t with
  | nil => simp [records,publicOnly,hits]
  | cons v t ih =>
    obtain ⟨u,x,y⟩ := v
    cases u with
    | none => simpa [records,publicOnly,Finset.filter_insert] using ih
    | some j =>
      have inc (i : Fin 3) : (records ks S ((some j,x,y)::t) i).card ≤
          (records ks S t i).card + (if j=ks i then 1 else 0) := by
        by_cases h : j=ks i
        · subst j
          simpa [records,Finset.filter_insert] using Finset.card_insert_le ((x,(finish S i).symm y)) (records ks S t i)
        · simpa [records,h,Finset.filter_insert]
      have hc := Finset.sum_le_sum (s := Finset.univ) (fun i _ => inc i)
      rw [Finset.sum_add_distrib] at hc
      apply hc.trans
      apply le_trans (Nat.add_le_add_right ih _)
      rw [Fin.sum_univ_three]
      simp [publicOnly,hits,triple,List.countP_cons,beq_iff_eq]
      omega

theorem probability [Fintype K] [Nonempty K] [Fintype X] [Nonempty X] (dummy : K)
    (S : Equiv.Perm X) (ask : Ask (Option K) X) (q : ℕ) :
    let k : ℝ := Fintype.card K
    let n : ℝ := Fintype.card X
    ((uniformOfFintype (Tables K X × Keys K)).toOuterMeasure
      {v | anyPath S v.2 (log ask (withStandard S v.1) q)}).toReal ≤
      459 * max (k/n) (Real.logb 2 n) * (q:ℝ)^2/k^3 + 3/k := by
  classical
  let μ := uniformOfFintype (Tables K X × Keys K)
  let E (i : Fin 3) : Set (Tables K X × Keys K) := {v | path (finish S i).symm (finish S (rotate i))
    (permute i v.2) (publicOnly (log ask (withStandard S v.1) q))}
  let B := 153 * max ((Fintype.card K:ℝ)/Fintype.card X) (Real.logb 2 (Fintype.card X)) *
    (q:ℝ)^2/(Fintype.card K:ℝ)^3 + 1/(Fintype.card K:ℝ)
  have hi (i : Fin 3) : (μ.toOuterMeasure (E i)).toReal ≤ B := by
    have h := fixed_standard dummy S (finish S i).symm (finish S (rotate i)) ask q
    let e := (Equiv.refl (Tables K X)).prodCongr (permute (K := K) i)
    dsimp only at h
    conv at h => lhs; rw [← uniformOfFintype_map_equiv e,PMF.toOuterMeasure_map_apply]
    exact h
  have hun : {v : Tables K X × Keys K | anyPath S v.2 (log ask (withStandard S v.1) q)} =
      (E 0 ∪ E 1) ∪ E 2 := by
    ext v
    constructor
    · rintro ⟨i,h⟩
      fin_cases i
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    · rintro ((h|h)|h)
      · exact ⟨0,h⟩
      · exact ⟨1,h⟩
      · exact ⟨2,h⟩
  have un (A B : Set (Tables K X × Keys K)) : (μ.toOuterMeasure (A∪B)).toReal ≤
      (μ.toOuterMeasure A).toReal+(μ.toOuterMeasure B).toReal := by
    rw [← ENNReal.toReal_add (toOuterMeasure_ne_top _ _) (toOuterMeasure_ne_top _ _)]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨toOuterMeasure_ne_top _ _,toOuterMeasure_ne_top _ _⟩) (MeasureTheory.measure_union_le (μ := μ.toOuterMeasure) _ _)
  dsimp only
  rw [hun]
  calc
    _ ≤ _ := un _ _
    _ ≤ (B+B)+B := add_le_add ((un _ _).trans (add_le_add (hi 0) (hi 1))) (hi 2)
    _ = _ := by unfold B; ring

end Foundations.TripleIdealCipher.Rotations
