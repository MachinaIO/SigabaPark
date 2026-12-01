import Definitions.Def_Foundations_IDPrivateGame
import Definitions.Def_Foundations_IDPrivatePortCost
import Definitions.Def_Foundations_IDRuntimeCost
/-! # Uniform cost of the unrestricted repeated-impersonation reduction
The polynomial charges the number of slots, adversary, parameter encoding,
key generator, honest prover and both native verifier machines. -/
namespace Foundations.IDPrivateGameCost
open SigabaNeo Cslib IDHostCircuit IDPrivateCapacity MerkleBounds
structure Task where
  p : ID.Params
  I : Impl ID.sig
  A : Machine 4
  r : ℕ
  j : Fin r
def fee (a : ID.Alg) (v : Task) := (v.I.machine a).cost
def size (v : Task) := (ID.paramsWord v.p).length+v.r+v.A.cost+fee .gen v+fee .prove1 v+
  fee .prove2 v+fee .verify1 v+fee .verify2 v
def argument (v : Task) := job v.p v.I v.A v.j
theorem charges (a : ID.Alg) : Poly size (fee a) := by
  have cases' : a=ID.Alg.gen ∨ a=ID.Alg.prove1 ∨ a=ID.Alg.prove2 ∨ a=ID.Alg.verify1 ∨ a=ID.Alg.verify2 := by
    fin_cases a <;> decide
  apply linear
  intro v
  rcases cases' with rfl|rfl|rfl|rfl|rfl <;> unfold size <;> omega
private theorem tm (a : ID.Alg) : Poly size (fun v => (v.I.machine a).time) :=
  (charges a).of_le fun v => Nat.le_add_right ..
private theorem param : Poly size (fun v => (ID.paramsWord v.p).length) := linear (by intro v;unfold size;omega)
private theorem slots : Poly size Task.r := linear (by intro v;unfold size;omega)
private theorem adv : Poly size (fun v => v.A.cost) := linear (by intro v;unfold size;omega)
private theorem limit : Poly size (fun v => IDHonestReply.limit v.I) :=
  ((const 2).mul (((tm .prove1).add (tm .verify1)).add (tm .prove2))).add (const 5)
private theorem budgeted : Poly size (fun v => (argument v).N) := by
  have clock := adv.of_le (f:=fun v => v.A.time) (fun v => Nat.le_add_right ..)
  have rows := slots.mul (((const 2).mul (((const 2).mul (tm .verify1)).add (const 4))).add (const 1))
  exact (const 32).mul (((((param.add (tm .gen)).add clock).add rows).add limit).add (const 1))
private theorem arg : Poly size (fun v => IDPrivateRouter.size (argument v)) := (budgeted.add slots).add param
private theorem wire (b : IDPrivateRouter.B) : Poly size (fun v => (b.gate (argument v)).M.cost) := by
  obtain ⟨Q,e,H⟩ := b.cost
  exact ((const Q).mul ((arg.add (const 1)).pow e)).of_le fun v => (b.gate _).cost.trans (H _)
private theorem continuation (ch : Fin 4) : Poly size (fun v =>
    (IDPrivatePort.post ch (argument v) (v.I.machine (IDPrivateCall.alg (decide (ch=2))))).M.cost) := by
  obtain ⟨K,d,H⟩ := IDPrivatePortCost.bound ch
  have base := arg.add (charges (IDPrivateCall.alg (decide (ch=2))))
  exact ((const K).mul ((base.add (const 1)).pow d)).of_le (fun v =>
    (IDPrivatePort.post ch (argument v) _).cost.trans (H (argument v,_)))
attribute [local irreducible] IDPrivatePort.post IDPrivateRouter.decision IDPrivateBoot.seed
theorem uniform : ∃ K d : ℕ,∀ v : Task,(IDPrivateGame.machine v.j v.p v.I v.A).cost≤K*(size v+1)^d := by
  let rt := fun v : Task => (⟨IDPrivateBoot.code (argument v) v.I (IDHonestReply.limit v.I),
    (IDPrivateBoot.seed.gate (argument v)).M,(argument v).N,v.A,0⟩ : IDRuntimeCost.Job 4 4)
  have sum (s : Finset (Fin 4)) : Poly size (fun v => ∑ ch∈s,
      (((rt v).c.pre ch).cost+((rt v).c.post ch).cost)) := by
    induction s using Finset.induction_on with
    | empty => simpa using (const 0 : Poly size (fun _ => 0))
    | insert ch s hn ih =>
      simp only [Finset.sum_insert hn]
      exact ((wire (IDPrivateRouter.decision ch)).add (continuation ch)).add ih
  have all : Poly size (fun v => IDRuntimeCost.size (rt v)) :=
    (((adv.add (wire IDPrivateBoot.seed)).add budgeted).add limit).add (sum Finset.univ)
  obtain ⟨K,d,H⟩ := IDRuntimeCost.uniform 4 4
  exact ((const K).mul ((all.add (const 1)).pow d)).of_le (fun v => H (rt v))
end Foundations.IDPrivateGameCost
