import Definitions.Def_Foundations_CommittedCircuit

open Foundations Foundations.CommittedCircuit
variable {q n m : ℕ} [Fact q.Prime] {G V C S : Type} [AddCommGroup G] [Module (ZMod q) G]
  [AddCommGroup V] [Module (ZMod q) V] [Fintype G] [DecidableEq G] [DecidableEq V]
variable (g : G) (ι : C ↪ ZMod q)
variable [Fintype C] [Nonempty C]

/-- In Attack Game 20.4 the adversary selects the statement and witness and receives a full conversation with an independent honest challenge. Its signed advantage equals the gate count times the signed advantage of one explicit ordinary-DDH test. -/
theorem Foundations.CommittedCircuit.adaptive_ddh_bound (hg : Function.Bijective (fun a : ZMod q => a • g))
    (first : PMF (First q n m V Unit S)) (D : S → Conversation q n m G V C → PMF Bool) :
    let B := single g ι (challengeStage first) (restore D)
    (experiment g ι first D false true).toReal - (experiment g ι first D true true).toReal =
      m*((ddh (q:=q) g false B true).toReal-(ddh (q:=q) g true B true).toReal) := by
  sorry
