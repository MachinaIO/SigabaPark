import Definitions.Def_Foundations_TripleIdealCipherFrozen

/-! Two extra public queries per recorded entry expose arbitrary prescribed
transforms of its output and input, so the straight-chain estimate applies
also across the wrap from the third permutation to the first. -/
namespace Foundations.TripleIdealCipher.Twisted
open PermutationDomains Cslib.Probability.PMF Frozen
variable {K X : Type}
abbrev Phase (K X : Type) := List (Entry K X) ⊕ ((Entry K X × List (Entry K X)) ⊕ (Entry K X × List (Entry K X)))

def stage : List (Entry K X) → Phase K X
  | [] => .inl []
  | e::t => match stage t with
    | .inl s => .inr (.inl (e,s))
    | .inr (.inl (v,s)) => .inr (.inr (v,s))
    | .inr (.inr (v,s)) => .inl (v::s)

def amplify (F G : X → X) (ask : Ask K X) : Ask K X := fun t =>
  match stage t with
  | .inl s => ask s
  | .inr (.inl (e,_)) => some (e.1,true,F e.2.2)
  | .inr (.inr (e,_)) => some (e.1,false,G e.2.1)

def expand (F G : X → X) (p : Tables K X) : List (Entry K X) → List (Entry K X)
  | [] => []
  | e::s => step p (e.1,false,G e.2.1)::step p (e.1,true,F e.2.2)::e::expand F G p s

theorem ready (F G : X → X) (p : Tables K X) (t : List (Entry K X)) :
    stage (expand F G p t) = .inl t := by
  induction t with
  | nil => rfl
  | cons e t ih => simp [expand,stage,ih]

theorem trace (F G : X → X) (ask : Ask K X) (p : Tables K X) (q : ℕ) :
    log (amplify F G ask) p (3*q) = expand F G p (log ask p q) := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [Nat.mul_succ]
    simp only [log,ih]
    cases h : ask (log ask p q) <;> simp [amplify,ready,stage,h,expand]

theorem included (F G : X → X) (p : Tables K X) {e : Entry K X} {s : List (Entry K X)}
    (h : e ∈ s) : e ∈ expand F G p s ∧
    step p (e.1,true,F e.2.2) ∈ expand F G p s ∧ step p (e.1,false,G e.2.1) ∈ expand F G p s := by
  induction s with
  | nil => simp at h
  | cons v s ih =>
    rcases List.mem_cons.mp h with rfl|hm
    · simp [expand]
    · obtain ⟨h₁,h₂,h₃⟩ := ih hm
      simp [expand,h₁,h₂,h₃]

def path (F G : X → X) (ks : Keys K) (s : List (Entry K X)) : Prop :=
  ∃ a b e f, (ks.1,a,b) ∈ s ∧ (ks.2.1,F b,G e) ∈ s ∧ (ks.2.2,e,f) ∈ s

theorem dominated (F G : X → X) (ks : Keys K) (p : Tables K X) (s : List (Entry K X)) :
    path F G ks s → joined ks (expand F G p s) := by
  rintro ⟨a,b,e,f,h₁,h₂,h₃⟩
  exact ⟨_,_,_,_,(included F G p h₁).2.1,(included F G p h₂).1,(included F G p h₃).2.2⟩

theorem fixed_standard [Fintype K] [DecidableEq K] [Nonempty K] [Fintype X] [DecidableEq X]
    [Nonempty X] (dummy : K) (S : Equiv.Perm X) (F G : X → X) (ask : Ask (Option K) X) (q : ℕ) :
    let k : ℝ := Fintype.card K
    let n : ℝ := Fintype.card X
    ((uniformOfFintype (Tables K X × Keys K)).toOuterMeasure
      {v | path F G v.2 (publicOnly (log ask (withStandard S v.1) q))}).toReal ≤
      153 * max (k/n) (Real.logb 2 n) * (q:ℝ)^2/k^3 + 1/k := by
  let A := simulate dummy S ask
  have hb := sharp (amplify F G A) (3*q)
  apply le_trans _ (hb.trans_eq (by push_cast; ring))
  unfold chainProbability
  apply ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top ((MeasureTheory.OuterMeasure.mono _ (Set.subset_univ _)).trans (le_of_eq ((PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr (Set.subset_univ _)))))
  apply MeasureTheory.OuterMeasure.mono
  rintro ⟨p,ks⟩ hp
  change joined ks (log (amplify F G A) p (3*q))
  rw [trace]
  apply dominated
  obtain ⟨a,b,e,f,h₁,h₂,h₃⟩ := hp
  rw [← simulation dummy S ask p q] at h₁ h₂ h₃
  exact ⟨a,b,e,f,Frozen.publicIncluded _ _ _ _ h₁,Frozen.publicIncluded _ _ _ _ h₂,
    Frozen.publicIncluded _ _ _ _ h₃⟩

end Foundations.TripleIdealCipher.Twisted
