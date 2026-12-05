import Definitions.Def_Foundations_TripleIdealCipherJoint

/-! All-budget comparison for the adaptive standard and public ideal-cipher
experiments, averaging over three independently sampled keys with replacement. -/
namespace Foundations.TripleIdealCipher.AllBudgets
open PermutationDomains Frozen AdaptiveAtoms Heavy Rotations TableAverage Joint Cslib.Probability.PMF
variable {K X : Type} [Fintype K] [DecidableEq K] [Nonempty K] [Fintype X] [DecidableEq X] [Nonempty X]

def repeats (ks : Keys K) := ks.1=ks.2.1 ∨ ks.1=ks.2.2 ∨ ks.2.1=ks.2.2
theorem labels (ks : Keys K) (h : ¬repeats ks) : ∃ f : Fin 3 ↪ K, Rotations.triple f=ks := by
  let v : Fin 3 → K := ![ks.1,ks.2.1,ks.2.2]
  have hinj : Function.Injective v := by
    intro i j eq
    fin_cases i <;> fin_cases j <;> simp_all [v,repeats,eq_comm]
  exact ⟨⟨v,hinj⟩,rfl⟩

theorem repeatMass : mean (fun ks : Keys K => bit (repeats ks)) ≤ 3/(Fintype.card K:ℝ) := by
  classical
  have hm (a b c : K) : bit (repeats (a,b,c)) ≤ bit (a=b)+bit (a=c)+bit (b=c) := by
    by_cases hab : a=b <;> by_cases hac : a=c <;> by_cases hbc : b=c <;> simp [bit,repeats,hab,hac,hbc] <;> split_ifs <;> norm_num
  apply le_trans (mono (fun ks : Keys K => hm ks.1 ks.2.1 ks.2.2))
  have single (a : K) : (∑ b : K, bit (a=b))=1  := by
    rw [Finset.sum_eq_single a]
    · simp [bit]
    · intro b _ h; simp [bit,Ne.symm h]
    · simp
  simp only [mean,Keys,Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,Finset.sum_add_distrib,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.mul_sum,single,mul_one]
  apply le_of_eq
  field_simp
  <;> ring

theorem problemMass (S : Equiv.Perm X) (ask : Ask (Option K) X) (q : ℕ) (H : ℝ) (pos : 0<H) :
    let k : ℝ := Fintype.card K
    let n : ℝ := Fintype.card X
    mean (fun ks : Keys K => mean (fun p => bit (problem S ks H (log ask (withStandard S p) q)))) ≤
        459*max (k/n) (Real.logb 2 n)*(q:ℝ)^2/k^3 + 3/k + 3*q/(H*k) := by
  classical
  let t (p : Tables K X) := log ask (withStandard S p) q
  let a (ks : Keys K) (p : Tables K X) := bit (anyPath S ks (t p))
  let b (ks : Keys K) (p : Tables K X) := bit (H < (hits ks (publicOnly (t p)):ℝ))
  dsimp only
  have union (ks : Keys K) (p : Tables K X) : bit (problem S ks H (t p)) ≤ a ks p+b ks p := by
    dsimp [a,b,problem,bit]; split_ifs <;> simp_all
  apply le_trans (mono (fun ks : Keys K => mono (union ks)))
  simp_rw [add]
  apply add_le_add
  · rw [commute a,← prod (fun z : Tables K X × Keys K => a z.2 z.1)]
    have hc := Rotations.probability (Classical.ofNonempty : K) S ask q
    dsimp only at hc
    rw [mass] at hc
    exact hc
  · rw [commute b,← const (A := Tables K X) (3*(q:ℝ)/(H*Fintype.card K))]
    apply mono
    intro p
    let d := ⌊H⌋₊+1
    have hd : H < (d:ℝ) := by simpa [d] using Nat.lt_floor_add_one H
    have hh := Heavy.tail ask (withStandard S p) q d (by dsimp [d];omega)
    rw [mass] at hh
    apply le_trans _ (hh.trans (by gcongr))
    apply mono
    intro ks
    have impl : H < (hits ks (publicOnly (t p)):ℝ) → d ≤ hits ks (publicOnly (t p)) := by
      intro hp
      exact Nat.succ_le_of_lt (Nat.floor_lt (le_of_lt pos) |>.mpr hp)
    simp only [b,bit,Set.mem_setOf_eq]
    dsimp only [t] at impl ⊢
    split_ifs <;> simp_all

theorem deterministic (ask : Ask (Option K) X) (q : ℕ) (H : ℝ) (hH : 0<H)
    (test : List (Entry (Option K) X) → Prop) :
    let k : ℝ := Fintype.card K
    let n : ℝ := Fintype.card X
    |experiment id ask q test-realGame ask q test| ≤
      459*max (k/n) (Real.logb 2 n)*(q:ℝ)^2/k^3 + 2*H^2/n + 3*q/(H*k) + 6/k := by
  classical
  let I := experiment id ask q test
  let L := 2*H^2/Fintype.card X
  let b (ks : Keys K) (S : Equiv.Perm X) := mean (fun p => bit (problem S ks H (log ask (withStandard S p) q)))
  have bpos (ks : Keys K) : 0≤mean (b ks) := by
    unfold b mean bit;positivity
  have hk (ks : Keys K) : |I-real ks ask q test| ≤ (L+mean (b ks))+bit (repeats ks) := by
    by_cases rep : repeats ks
    · have cap (p : PMF (Tables (Option K) X)) (s : Set (Tables (Option K) X)) : (p.toOuterMeasure s).toReal≤1 := by
        have hh := (p.toOuterMeasure.mono (Set.subset_univ s)).trans_eq ((PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr (Set.subset_univ _))
        simpa using ENNReal.toReal_mono ENNReal.one_ne_top hh
      have lpos : 0≤L := by dsimp [L]; positivity
      simp only [bit,rep,ite_true]
      unfold I experiment real
      apply abs_le.mpr
      constructor <;> linarith [cap (uniformOfFintype (Tables (Option K) X)) {p | test (log ask (fun u => p (id u)) q)},
        cap (uniformOfFintype (Tables (Option K) X)) {p | test (log ask (table ks (fun j => p (some j))) q)},
        ENNReal.toReal_nonneg (a := (uniformOfFintype (Tables (Option K) X)).toOuterMeasure {p | test (log ask (fun u => p (id u)) q)}),
        ENNReal.toReal_nonneg (a := (uniformOfFintype (Tables (Option K) X)).toOuterMeasure {p | test (log ask (table ks (fun j => p (some j))) q)}),bpos ks]
    · obtain ⟨f,hf⟩ := labels ks rep
      rw [show bit (repeats ks)=0 by simp [bit,rep],add_zero,←hf]
      exact fixed f ask q H test
  have hb := mono hk
  simp_rw [add,const] at hb
  rw [commute b] at hb
  have hmean := mono (fun S : Equiv.Perm X => problemMass S ask q H hH)
  rw [const] at hmean
  change |I-mean (fun ks => real ks ask q test)| ≤ _
  have hg := gap (fun _ : Keys K => I) (fun ks => real ks ask q test)
  rw [const] at hg
  dsimp only [L] at hb
  dsimp only [b] at hb
  apply (hg.trans hb).trans
  apply (add_le_add (add_le_add le_rfl hmean) (repeatMass (K := K))).trans_eq
  ring

end Foundations.TripleIdealCipher.AllBudgets
