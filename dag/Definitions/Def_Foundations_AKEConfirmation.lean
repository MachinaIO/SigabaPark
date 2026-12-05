import Definitions.Def_Foundations_AKEPublicROQuery
import CslibFrontier.Languages.Probabilistic.UntilBad.Flag

/-! # Adaptive guesses of an unrevealed AKE5 confirmation value
Normal channels may update a randomized independent host. Confirmation
queries compare a candidate against a hidden word. Exposure stops further
checks. Up to the first successful comparison, returning false on every
check gives the same probability of encountering that hidden word.
-/
namespace Foundations.AKEConfirmation
open SigabaNeo Cslib AKEPartner

inductive Action where
  | normal
  | check (guess : W)
  | expose

structure State (S : Type) where
  base : S
  guesses : List W := []
  exposed : Bool := false

variable {ports : ℕ} {S : Type}
abbrev Q (n : ℕ) := Fin n × W

def next (a : Action) (secret : Option W) (st : State S) (out : W × S) : W × State S :=
  if st.exposed then (out.1,{st with base:=out.2}) else
  match a with
  | .normal => (out.1,{st with base:=out.2})
  | .expose => (out.1,{st with base:=out.2,exposed:=true})
  | .check w => ([decide (secret=some w)],⟨out.2,w::st.guesses,false⟩)

noncomputable def oracle (O : Q ports → StateT S PMF W) (action : Q ports → S → Action)
    (secret : Option W) (q : Q ports) (s : State S) :=
  (O q s.base).map (next (action q s.base) secret s)

private theorem monotone (a : Action) (key : Option W) (s : State S) (o : W × S) (k : W)
    (hit : k∈s.guesses) : k∈(next a key s o).2.guesses := by
  cases a <;> cases h : s.exposed <;> simp [next,h,hit]

private theorem equal (a : Action) (s : State S) (o : W × S) (k : W) (x : W × State S)
    (clean : k∉x.2.guesses) : next a (some k) s o=x ↔ next a none s o=x := by
  cases e : s.exposed
  · cases a with
    | normal => simp [next,e]
    | expose => simp [next,e]
    | check w =>
      by_cases sameKey : k=w
      · subst w;constructor <;> intro eq <;> subst x <;> simp [next,e] at clean
      · simp [next,e,sameKey]
  · simp [next,e]

theorem hidden (O : Q ports → StateT S PMF W) (action : Q ports → S → Action)
    (A : Machine ports) (input k : W) (s : State S) :
    (A.runWith (oracle O action (some k)) input s).toOuterMeasure {r | k∈r.2.guesses}=
      (A.runWith (oracle O action none) input s).toOuterMeasure {r | k∈r.2.guesses} := by
  classical
  have law : OracleComp.IdenticalUntilBad (oracle O action (some k)) (oracle O action none)
      (fun t => k∈t.guesses) := by
    constructor
    · intro q t _ v t' clean
      simp only [oracle,PMF.map_apply]
      apply tsum_congr
      intro o
      simp only [eq_comm (a:=(v,t'))]
      simp only [equal (action q t.base) t o k (v,t') clean]
    · intro q t h x hx
      obtain ⟨o,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hx
      exact monotone _ _ _ _ _ h
    · intro q t h x hx
      obtain ⟨o,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hx
      exact monotone _ _ _ _ _ h
  exact law.probOracleComp.bad_eq (A.machine.runOracle A.time input) s

theorem budget (O : Q ports → StateT S PMF W) (action : Q ports → S → Action)
    (A : Machine ports) (input : W) (s : S) (r : W × State S)
    (hr : r∈(A.runWith (oracle O action none) input {base:=s}).support) : r.2.guesses.length≤A.time := by
  obtain ⟨v,t⟩ := r
  rw [←Nat.zero_add A.time]
  apply OracleComp.IsCostBounded.measure_le (A.machine.query_bounds_runOracle A.time input).1 _
    (fun st : State S => st.guesses.length) _ hr
  intro q u v' t' h
  cases q with
  | inl j =>
    change (v',t')∈(StateT.lift (ProbComp.unifOracle j) u).support at h
    simp only [StateT.lift,Probability.PMF.monad_bind_eq_bind,Probability.PMF.monad_pure_eq_pure,
      PMF.mem_support_bind_iff,PMF.mem_support_pure_iff,Prod.mk.injEq] at h
    obtain ⟨_,_,_,rfl⟩ := h
    simp
  | inr q =>
    obtain ⟨o,_,eq⟩ := (PMF.mem_support_map_iff ..).mp h
    have same : (next (action q u.base) none u o).2=t' := (Prod.mk.inj eq).2
    rw [←same]
    cases a : action q u.base <;> cases e : u.exposed <;> simp [next,e,a]

noncomputable def score (O : Q ports → StateT S PMF W) (action : Q ports → S → Action)
    (A : Machine ports) (input k : W) (s : S) : PMF Bool :=
  (A.runWith (oracle O action (some k)) input {base:=s}).map fun r => decide (k∈r.2.guesses)

private theorem score_bit {α : Type} (D : PMF α) (P : α → Prop) [DecidablePred P] :
    (D.map (fun a => decide (P a))) true=D.toOuterMeasure {a | P a} := by
  calc
    _ = (D.map (fun a => decide (P a))).toOuterMeasure {true} := (PMF.toOuterMeasure_apply_singleton ..).symm
    _ = _ := by rw [PMF.toOuterMeasure_map_apply];congr 1;ext x;simp

theorem blind_bound (O : Q ports → StateT S PMF W) (action : Q ports → S → Action)
    (A : Machine ports) (input : W) (s : S) (n : ℕ) :
    ((uniformWord n).bind (fun k => score O action A input k s)) true≤(A.time : ENNReal)*((1:ENNReal)/2^n) := by
  classical
  let D := A.runWith (oracle O action none) input ({base:=s} : State S)
  have replace (k : W) : score O action A input k s true=(D.map (fun r => decide (k∈r.2.guesses))) true := by
    rw [score,score_bit,score_bit]
    exact hidden O action A input k ({base:=s} : State S)
  rw [PMF.bind_apply]
  simp_rw [replace]
  rw [←PMF.bind_apply]
  have swap : (uniformWord n).bind (fun k => D.map (fun r => decide (k∈r.2.guesses)))=
      D.bind (fun r => (uniformWord n).map (fun k => decide (k∈r.2.guesses))) := by
    simp only [←PMF.bind_pure_comp,Function.comp_def];apply PMF.bind_comm
  rw [swap,PMF.bind_apply]
  calc
    _ ≤ ∑' r, D r*((A.time : ENNReal)*((1:ENNReal)/2^n)) := by
      apply tsum_le_tsum;intro r
      by_cases hr : r∈D.support
      · apply mul_le_mul' le_rfl
        rw [score_bit]
        have bound := BitString.toOuterMeasure_uniformList_finset_le n r.2.guesses.toFinset
        have size := (List.toFinset_card_le r.2.guesses).trans (budget _ _ _ _ _ _ hr)
        have card : (r.2.guesses.toFinset.card : ENNReal)≤A.time := by exact_mod_cast size
        exact (by simpa using bound : (uniformWord n).toOuterMeasure {k | k∈r.2.guesses}≤_).trans (mul_le_mul' card le_rfl)
      · simp [(PMF.apply_eq_zero_iff ..).2 hr]
    _ = _ := by rw [ENNReal.tsum_mul_right,PMF.tsum_coe,one_mul]

end Foundations.AKEConfirmation
