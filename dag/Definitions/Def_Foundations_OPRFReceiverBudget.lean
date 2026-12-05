import Definitions.Def_Foundations_OPRFReceiverArithmetic
import Definitions.Def_Foundations_GQCost

/-! Uniform clock and description bound for the two variable-input receiver
phases, including all argument, result, and saved-state routing machines. -/
set_option maxRecDepth 8192
namespace Foundations.OPRFReceiverArithmetic
open SigabaNeo RSAHashStages RSAHashWires ShamirRoot GQCost MerkleBounds
abbrev Params := ℕ × ℕ × ℕ
abbrev size (i : Params) := i.1
abbrev P := Poly size

private theorem powBound (m : Params → ℕ) : P (fun i => (OPRFRegisterPower.machine i.1 (m i)).cost) := by
  have w : P Prod.fst := linear (fun _ => by simp [size])
  apply ((MerkleBounds.const 100000000000000000000000000).mul
    ((((MerkleBounds.const 10).mul w).add (MerkleBounds.const 16)).pow 5)).of_le
  exact fun i => OPRFRegisterPower.cost _ _

private theorem pushBound (n : ℕ) (a : Params → Expr) (m : Params → ℕ) (body : Params → Stage)
    (e : P (fun i => width (bytes (dims i.1 n)) (dims i.1 n) (a i))) (B : P (fun i => (body i).bound)) :
    P (fun i => (bindOp (dims i.1 n) (a i) (OPRFRegisterPower.machine i.1 (m i)) (body i)).bound) := by
  apply sqStage (sv _ _ _ ?_ e (powBound m)) B
  simp only [dims,bytes,List.sum_replicate_nat,List.length_replicate]
  exact ((MerkleBounds.const 2).mul ((MerkleBounds.const n).mul (linear (fun _ => by simp [size])))).add (MerkleBounds.const n)

private theorem lastBound (n : ℕ) (a : Params → Expr) (m : Params → ℕ)
    (e : P (fun i => width (bytes (dims i.1 n)) (dims i.1 n) (a i))) :
    P (fun i => (call (dims i.1 n) (a i) (OPRFRegisterPower.machine i.1 (m i))).bound) := by
  apply sqStage (rt _ _ ?_ e) (powBound m)
  simp only [dims,bytes,List.sum_replicate_nat,List.length_replicate]
  exact ((MerkleBounds.const 2).mul ((MerkleBounds.const n).mul (linear (fun _ => by simp [size])))).add (MerkleBounds.const n)

theorem uniform : ∃ K d : ℕ, ∀ w p q, (blind w p).M.cost+(unblind w p q).M.cost ≤ K*(w+1)^d := by
  have w : P Prod.fst := linear (fun _ => by simp [size])
  have B : P (fun i => (blind i.1 i.2.1).bound) := by
    unfold blind
    apply pushBound _ _ _ _ ?_ (lastBound _ _ _ ?_)
    all_goals simp [dims,powArg,lit,width,OPRFRegisterPower.num,List.replicate_succ]
    all_goals exact (w.add w).add w
  have U : P (fun i => (unblind i.1 i.2.1 i.2.2).bound) := by
    unfold unblind
    apply pushBound _ _ _ _ ?_ (pushBound _ _ _ _ ?_ (pushBound _ _ _ _ ?_ (lastBound _ _ _ ?_)))
    all_goals simp [dims,powArg,lit,width,OPRFRegisterPower.num,List.replicate_succ]
    all_goals exact (w.add w).add w
  obtain ⟨C,d,h⟩ := B.add U
  exact ⟨C,d,fun w p q => (Nat.add_le_add (Stage.cost _) (Stage.cost _)).trans (h (w,p,q))⟩
end Foundations.OPRFReceiverArithmetic
