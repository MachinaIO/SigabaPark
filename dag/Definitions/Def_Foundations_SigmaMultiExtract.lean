import Definitions.Def_Foundations_SigmaSchedule
import Definitions.Def_Foundations_SigmaImpersonation

/-! # Multi-extraction with a single replay budget

Boneh–Shoup v0.6, Theorem 19.24. The initial run may report any subset of B
accepting conversations, for adaptively selected statements and commitments. The
extractor's replay trace stops after K requests across all positions combined.
Fixing the adversary's private coins gives the strategy below; the probability
bound holds for each such strategy independently.
-/
namespace Foundations.SigmaMultiExtract
open SigmaSchedule SigmaCompose SigmaImpersonation
variable {C X Y T Z : Type} [Fintype C] [Nonempty C] [DecidableEq C] {B K : ℕ}

structure Strategy (C Y T Z : Type) (B : ℕ) where
  query : (j : Fin B) → (Fin j.val → C) → Y × T
  selected : (Fin B → C) → Fin B → Bool
  answer : (Fin B → C) → Fin B → Z

variable (P : Protocol C X Y T Z) (A : Strategy C Y T Z B)
def qt (h : Fin B → C) (j : Fin B) := A.query j (priorChallenges h j)
open Classical in
noncomputable def ok (h : Fin B → C) (j : Fin B) := A.selected h j &&
  decide (P.accept (qt A h j).1 (qt A h j).2 (h j) (A.answer h j))

def row (s : Finset C) : (k : ℕ) → (Fin k → C) → List C
  | 0,_ => []
  | k+1,v => v 0 :: (if v 0∈s then [] else row s k (fun i => v i.succ))

theorem row_length (s : Finset C) (k : ℕ) (v : Fin k → C) : (row s k v).length=retries s k v := by
  induction k with
  | zero => rfl
  | succ k ih => by_cases h : v 0∈s <;> simp [row,retries,h,ih,Nat.add_comm]

theorem row_hit (s : Finset C) (k : ℕ) (v : Fin k → C) (hw : retries s k v<k) :
    ∃ a∈row s k v,a∈s := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : v 0∈s
    · exact ⟨v 0,by simp [row,h],h⟩
    · simp only [retries,h,ite_false] at hw
      obtain ⟨a,ha,hs⟩ := ih (fun i => v i.succ) (by omega)
      exact ⟨a,by simp [row,h,ha],hs⟩

def jobs (success : (Fin B → C) → Fin B → Bool) (h : Fin B → C) (v : Fin B → Fin K → C) (j : Fin B) :=
  if success h j then (row ((accepted success h j).erase (h j)) K (v j)).map (j,·) else []

theorem job_length (success : (Fin B → C) → Fin B → Bool) (h : Fin B → C) (v : Fin B → Fin K → C) (j) :
    (jobs success h v j).length=replays success h v j := by
  by_cases b : success h j=true <;> simp [jobs,replays,cost,accepted,b,row_length]

/-- Each pair in the trace is one rerun of the adversary at that challenge. -/
def trace (success : (Fin B → C) → Fin B → Bool) (h : Fin B → C) (v : Fin B → Fin K → C) :=
  ((List.finRange B).flatMap (jobs success h v)).take K

theorem trace_le (success : (Fin B → C) → Fin B → Bool) (h : Fin B → C) (v : Fin B → Fin K → C) :
    (trace success h v).length≤K := List.length_take_le ..

theorem full_length (success : (Fin B → C) → Fin B → Bool) (h : Fin B → C) (v : Fin B → Fin K → C) :
    ((List.finRange B).flatMap (jobs success h v)).length = ∑ j,replays success h v j := by
  simp only [List.length_flatMap,Function.comp_def,job_length]
  rw [← List.ofFn_eq_map,Fin.sum_ofFn]

def findChallenge (success : (Fin B → C) → Fin B → Bool) (h : Fin B → C) (v : Fin B → Fin K → C) (j : Fin B) :=
  (trace success h v).find? fun a => a.1=j ∧ a.2≠h j ∧ success (Function.update h j a.2) j=true

theorem found (success : (Fin B → C) → Fin B → Bool) (h : Fin B → C) (v : Fin B → Fin K → C)
    (hc : (∑ j,replays success h v j)<K) (j : Fin B) (hj : success h j=true) :
    (findChallenge success h v j).isSome := by
  have hrow := (Finset.single_le_sum (fun (i : Fin B) _ => Nat.zero_le (replays success h v i)) (Finset.mem_univ j)).trans_lt hc
  have hmem : h j ∈ accepted success h j := by simp [accepted,hj]
  rw [replays,cost,ite_eq_left hmem] at hrow
  obtain ⟨a,ha,hs⟩ := row_hit _ _ _ hrow
  obtain ⟨hd,ha'⟩ := Finset.mem_erase.mp hs
  have hgood : success (Function.update h j a) j=true := (Finset.mem_filter.mp ha').2
  rw [findChallenge,List.find?_isSome]
  refine ⟨(j,a),?_,by simp [hd,hgood]⟩
  rw [trace,List.take_of_length_le (by rw [full_length];exact hc.le)]
  apply List.mem_flatMap.mpr
  exact ⟨j,List.mem_finRange _,by simp [jobs,hj,ha]⟩

noncomputable def output (h : Fin B → C) (v : Fin B → Fin K → C) (j : Fin B) : Option X :=
  if ok P A h j then (findChallenge (ok P A) h v j).map fun a =>
    P.extract (qt A h j).1 (qt A h j).2 (h j) (A.answer h j) a.2 (A.answer (Function.update h j a.2) j)
  else none

theorem valid (hs : P.Sound) (h : Fin B → C) (v : Fin B → Fin K → C) (j : Fin B) (x : X)
    (hx : output P A h v j=some x) : P.rel x (qt A h j).1 := by
  classical
  simp only [output] at hx
  split at hx
  next ho =>
    rcases e : findChallenge (ok P A) h v j with _ | a
    · simp [e] at hx
    · simp [e] at hx
      subst x
      have good := List.find?_some e
      simp only [decide_eq_true_eq] at good
      have old := (Bool.and_eq_true_iff.mp ho).2
      have fresh := (Bool.and_eq_true_iff.mp good.2.2).2
      have prefixEq : priorChallenges (Function.update h j a.2) j = priorChallenges h j := by
        funext i
        apply Function.update_of_ne
        exact fun eq => (Nat.ne_of_lt i.isLt) (congrArg Fin.val eq)
      have qeq : qt A (Function.update h j a.2) j=qt A h j := congrArg (A.query j) prefixEq
      have fresh' := of_decide_eq_true fresh
      rw [qeq,Function.update_self] at fresh'
      exact hs _ _ _ _ _ _ good.2.1.symm (of_decide_eq_true old) fresh'
  next => simp at hx

noncomputable def failed (h : Fin B → C) (v : Fin B → Fin K → C) := (List.finRange B).any fun j =>
  ok P A h j && (output P A h v j).isNone

theorem failure_bound (hk : K≤Fintype.card C) (hp : 0<K) (θ : ℝ) (budget : (2:ℝ)*B ≤ K*θ) :
    avg (fun p : (Fin B → C) × (Fin B → Fin K → C) => if failed P A p.1 p.2 then (1:ℝ) else 0) ≤ θ := by
  apply le_trans (Finset.expect_le_expect ?_) (global (ok P A) hk hp θ budget)
  intro p _
  by_cases ht : K≤∑ j,replays (ok P A) p.1 p.2 j
  · simp only [ht,ite_true];split <;> norm_num
  · have hf : failed P A p.1 p.2=false := by
      apply Bool.eq_false_iff.mpr
      intro e
      obtain ⟨j,_,hj⟩ := List.any_eq_true.mp e
      obtain ⟨ho,hn⟩ := Bool.and_eq_true_iff.mp hj
      have he := found (ok P A) p.1 p.2 (by omega) j ho
      simp only [output,ho,ite_true,Option.isNone_map] at hn
      cases e : findChallenge (ok P A) p.1 p.2 j <;> simp [e] at hn he
    simp [ht,hf]

theorem ceil_budget (hB : 0<B) (θ : ℝ) (ht : 0<θ)
    (hn : 2*(B:ℝ)/(Fintype.card C) ≤ θ) :
    let k := ⌈2*(B:ℝ)/θ⌉₊
    avg (fun p : (Fin B → C) × (Fin B → Fin k → C) =>
      if failed P A p.1 p.2 then (1:ℝ) else 0) ≤ θ := by
  have hN : 0 < (Fintype.card C : ℝ) := by exact_mod_cast Fintype.card_pos
  apply failure_bound
  · apply Nat.ceil_le.mpr
    apply (div_le_iff₀ ht).mpr
    simpa [mul_comm] using (div_le_iff₀ hN).mp hn
  · exact Nat.one_le_ceil_iff.mpr (by positivity)
  · exact (div_le_iff₀ ht).mp (Nat.le_ceil _)
end Foundations.SigmaMultiExtract
