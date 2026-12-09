import Definitions.Def_Foundations_TripleIdealCipherCutoff
import CslibFrontier.Probability.PMF.Map

/-! Conditioning on the standard permutation in the 3E experiment.
Given distinct first, second and last key labels, one independent table cell
can be exchanged with the standard permutation by a bijective change of variables. -/
namespace Foundations.TripleIdealCipher.Frozen
open PermutationDomains Cslib.Probability.PMF
variable {K X : Type} [DecidableEq K]

def firstTwo (a b : K) (p : Tables (Option K) X) := (p (some a)).trans (p (some b))

def solve (a b c : K) (p : Tables (Option K) X) : Tables (Option K) X
  | none => (firstTwo a b p).trans (p (some c))
  | some j => if j=c then (firstTwo a b p).symm.trans (p none) else p (some j)

private theorem prefix_same (a b c : K) (p : Tables (Option K) X) (ha : a ≠ c) (hb : b ≠ c) :
    firstTwo a b (solve a b c p) = firstTwo a b p := by simp [firstTwo,solve,ha,hb]

def exchange (a b c : K) (ha : a ≠ c) (hb : b ≠ c) : Tables (Option K) X ≃ Tables (Option K) X :=
  let inv (p : Tables (Option K) X) : solve a b c (solve a b c p) = p := by
    funext u
    cases u with
    | none =>
      change (firstTwo a b (solve a b c p)).trans (solve a b c p (some c)) = _
      rw [prefix_same _ _ _ _ ha hb]
      ext x
      simp [solve]
    | some j =>
      by_cases hj : j=c
      · subst j
        simp only [solve,ite_true,prefix_same _ _ _ _ ha hb]
        ext x
        simp
      · simp [solve,hj]
  ⟨solve a b c,solve a b c,inv,inv⟩

/-- In these coordinates the standard oracle stays the independently sampled S;
only the public cipher at c is programmed. -/
def conditioned (a b c : K) (p : Tables (Option K) X) : Tables (Option K) X
  | none => p none
  | some j => solve a b c p (some j)

theorem real_law [Fintype K] [Nonempty K] [Fintype X] [DecidableEq X] (a b c : K)
    (ha : a ≠ c) (hb : b ≠ c) (ask : Ask (Option K) X) (q : ℕ)
    (test : List (Entry (Option K) X) → Prop) :
    real (a,b,c) ask q test =
    ((uniformOfFintype (Tables (Option K) X)).toOuterMeasure
      {p | test (log ask (conditioned a b c p) q)}).toReal := by
  let E := exchange (X := X) a b c ha hb
  have ht (p : Tables (Option K) X) :
      table (a,b,c) (fun j => E p (some j)) = conditioned a b c p := by
    funext u
    cases u with
    | some j => rfl
    | none =>
      ext x
      simp [table,cascade,E,exchange,solve,firstTwo,conditioned,ha,hb]
  unfold real
  conv_lhs => rw [← uniformOfFintype_map_equiv E, PMF.toOuterMeasure_map_apply]
  congr 2
  ext p
  change test (log ask (table (a,b,c) (fun j => E p (some j))) q) ↔ _
  rw [ht]
  rfl

/-- Public-only challenger for any interleaving of standard and ideal queries.
A standard query consumes one dummy public query; its independently computed
answer (in either direction) is supplied to the embedded strategy. -/
private def liftEntry (e : Entry K X) : Entry (Option K) X := (some e.1,e.2)

def recover (S : Equiv.Perm X) (ask : Ask (Option K) X) :
    List (Entry K X) → List (Entry (Option K) X)
  | [] => []
  | e::es =>
    let t := recover S ask es
    match ask t with
    | none => t
    | some (none,d,x) => step (fun _ => S) (none,d,x)::t
    | some (some _,_,_) => liftEntry e::t

def simulate (dummy : K) (S : Equiv.Perm X) (ask : Ask (Option K) X) : Ask K X :=
  fun es => (ask (recover S ask es)).map (fun v => (v.1.getD dummy,v.2))

def withStandard (S : Equiv.Perm X) (p : Tables K X) : Tables (Option K) X := fun u => u.elim S p

theorem simulation (dummy : K) (S : Equiv.Perm X) (ask : Ask (Option K) X)
    (p : Tables K X) (q : ℕ) :
    recover S ask (log (simulate dummy S ask) p q) = log ask (withStandard S p) q := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [log,log]
    simp only [simulate] at *
    rw [ih]
    cases hc : ask (log ask (withStandard S p) q) with
    | none => simpa using ih
    | some cmd =>
      obtain ⟨u,d,x⟩ := cmd
      cases u <;> cases d <;> simp [recover,ih,hc,step,withStandard,liftEntry]


def publicOnly (t : List (Entry (Option K) X)) : List (Entry K X) :=
  t.filterMap (fun e => e.1.map (fun j => (j,e.2)))

theorem publicIncluded (S : Equiv.Perm X) (ask : Ask (Option K) X) (es : List (Entry K X)) :
    ∀ e ∈ publicOnly (recover S ask es), e ∈ es := by
  induction es with
  | nil => simp [recover,publicOnly]
  | cons v es ih =>
    cases hc : ask (recover S ask es) with
    | none => simpa [recover,hc] using fun e he => List.mem_cons_of_mem v (ih e he)
    | some cmd =>
      obtain ⟨u,d,x⟩ := cmd
      cases u <;> cases d <;> simp [publicOnly,recover,hc,step,liftEntry] at * <;> grind

noncomputable def interleavedChain [Fintype K] [Nonempty K] [Fintype X] [DecidableEq X]
    (S : Equiv.Perm X) (ask : Ask (Option K) X) (q : ℕ) : ℝ :=
  ((uniformOfFintype (Tables K X × Keys K)).toOuterMeasure
    {v | joined v.2 (publicOnly (log ask (withStandard S v.1) q))}).toReal

theorem chain_bound [Fintype K] [Nonempty K] [Fintype X] [Nonempty X] [DecidableEq X]
    (dummy : K) (S : Equiv.Perm X) (ask : Ask (Option K) X) (q : ℕ) :
    let k : ℝ := Fintype.card K
    let n : ℝ := Fintype.card X
    interleavedChain S ask q ≤ 17 * max (k/n) (Real.logb 2 n) * (q : ℝ)^2/k^3 + 1/k := by
  apply le_trans _ (sharp (simulate dummy S ask) q)
  unfold interleavedChain chainProbability
  apply ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top ((MeasureTheory.OuterMeasure.mono _ (Set.subset_univ _)).trans (le_of_eq ((PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr (Set.subset_univ _)))))
  apply MeasureTheory.OuterMeasure.mono
  rintro ⟨p,ks⟩ ⟨x,y,z,w,h₁,h₂,h₃⟩
  rw [← simulation dummy S ask p q] at h₁ h₂ h₃
  exact ⟨x,y,z,w,publicIncluded _ _ _ _ h₁,publicIncluded _ _ _ _ h₂,publicIncluded _ _ _ _ h₃⟩

end Foundations.TripleIdealCipher.Frozen
