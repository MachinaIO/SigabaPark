import Definitions.Def_Foundations_NumberKit
import CslibFrontier.Languages.Probabilistic.QueryCount
import CslibFrontier.Probability.PMF.Uniform
/-! # S/key with an adaptively chosen impersonation round
The printed protocol starts at iterate n+1. Its n available rounds therefore
use inversion targets at levels n+1 through 2. A guessed round q needs q
forward hash calls to reconstruct the complete public history from its target.
-/
namespace Foundations.IteratePassword
variable {X : Type} [DecidableEq X]

/-- Newest verifier state first, ending with the initial public verifier key. -/
def history (H : X → X) : ℕ → X → List X
  | 0,y => [y]
  | q+1,y => y :: history H q (H y)
def target (H : X → X) (k : X) (n q : ℕ) := H^[n+1-q] k

abbrev Policy (X : Type) := List X → Option X

/-- None requests one more honest transcript. Any impersonation ends the game. -/
def tryLevels (H : X → X) (k : X) (n : ℕ) (A : Policy X) : List ℕ → Bool
  | [] => false
  | q::qs =>
    let y := target H k n q
    match A (history H q y) with
    | none => tryLevels H k n A qs
    | some z => decide (H z=y)

def invert (H : X → X) (A : Policy X) (q : ℕ) (y : X) : Bool :=
  match A (history H q y) with
  | none => false
  | some z => decide (H z=y)

theorem history_law (H : X → X) (k : X) (n q : ℕ) (hq : q≤n) :
    history H q (target H k n q) = (List.range (q+1)).reverse.map (target H k n) := by
  induction q with
  | zero => simp [history,List.range_succ]
  | succ q ih =>
    have step : H (target H k n (q+1)) = target H k n q := by
      unfold target
      rw [show n+1-q=(n+1-(q+1))+1 by omega,Function.iterate_succ_apply']
    rw [history,step,ih (by omega),@List.range_succ (q+1),List.reverse_append]
    simp

theorem witnessed (H : X → X) (k : X) (n : ℕ) (A : Policy X) (qs : List ℕ)
    (ok : tryLevels H k n A qs=true) : ∃ q∈qs, invert H A q (target H k n q)=true := by
  induction qs with
  | nil => simp [tryLevels] at ok
  | cons q qs ih =>
    cases h : A (history H q (target H k n q)) with
    | none =>
      obtain ⟨i,hi,hit⟩ := ih (by simpa [tryLevels,h] using ok)
      exact ⟨i,List.mem_cons_of_mem _ hi,hit⟩
    | some z => exact ⟨q,List.mem_cons_self,simplifyHit h ok⟩
where
  simplifyHit {q : ℕ} {qs : List ℕ} {z : X} (h : A (history H q (target H k n q))=some z)
      (win : tryLevels H k n A (q::qs)=true) : invert H A q (target H k n q)=true := by
    simpa [tryLevels,invert,h] using win

noncomputable def mass {S : Type} (μ : PMF S) (test : S → Bool) : ENNReal := μ.map test true

theorem bound {S : Type} (μ : PMF S) (H : X → X) (n : ℕ) (key : S → X) (A : S → Policy X) :
    mass μ (fun s => tryLevels H (key s) n (A s) (List.range n)) ≤
    ∑ q ∈ Finset.range n, mass μ (fun s => invert H (A s) q (target H (key s) n q)) := by
  classical
  simp only [mass,PMF.map_apply]
  have swap (qs : Finset ℕ) (f : ℕ → S → ENNReal) : (∑ q ∈ qs, ∑' s, f q s) = ∑' s, ∑ q ∈ qs, f q s := by
    induction qs using Finset.induction_on with
    | empty => simp
    | insert q qs h ih => simp [Finset.sum_insert,h,tsum_add,ih]
  rw [swap]
  apply tsum_le_tsum
  intro s
  by_cases h : tryLevels H (key s) n (A s) (List.range n)=true
  · obtain ⟨q,hq,hit⟩ := witnessed _ _ _ _ _ h
    simp only [h,ite_true]
    apply le_trans ?_ (Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_range.mpr (List.mem_range.mp hq)))
    simp [hit]
  · simp [Ne.symm h]
open Cslib
/-- The candidate generator uses the challenge value directly. Its oracle is
forward evaluation of H. The final preimage check belongs to the challenger. -/
def rebuild : ℕ → X → OracleComp (fun _ : X => X) (List X)
  | 0,y => pure [y]
  | q+1,y => do
    let z ← OracleComp.query y
    let rest ← rebuild q z
    return y :: rest
def candidate (q : ℕ) (y : X) (A : Policy X) : OracleComp (fun _ : X => X) (Option X) := do
  return A (← rebuild q y)
theorem rebuild_law (H : X → X) (q : ℕ) (y : X) :
    OracleComp.interpret (fun x => PMF.pure (H x)) (rebuild q y) = PMF.pure (history H q y) := by
  induction q generalizing y with
  | zero => simp [rebuild,history]
  | succ q ih => simp [rebuild,history,ih]
theorem rebuild_cost (q : ℕ) (y : X) : (rebuild q y).IsQueryBounded q := by
  induction q generalizing y with
  | zero => exact .pure _ _
  | succ q ih =>
    apply OracleComp.IsCostBounded.liftBind
    intro z
    simpa using (ih z).bind fun rest => OracleComp.IsCostBounded.pure (y::rest) 0
theorem candidate_spec (H : X → X) (q : ℕ) (y : X) (A : Policy X) :
    (candidate q y A).IsQueryBounded q ∧
    OracleComp.interpret (fun x => PMF.pure (H x)) (candidate q y A) = PMF.pure (A (history H q y)) := by
  constructor
  · simpa [candidate] using (rebuild_cost q y).bind fun xs => OracleComp.IsCostBounded.pure (A xs) 0
  · simp [candidate,rebuild_law]
end Foundations.IteratePassword
