import Definitions.Def_Foundations_CommittedCircuitVector

open Cslib Foundations.CommittedCircuitVector Foundations.SigmaCircuit Foundations.SigmaAuxiliary
variable {q n m : ℕ} [Fact q.Prime] {G V : Type} [AddCommGroup G] [Module (ZMod q) G] [AddCommGroup V] [Module (ZMod q) V] [Fintype G] [DecidableEq G] [DecidableEq V] {C : Type} (ι : C ↪ ZMod q) (g : G)

/-- Section 20.4.3. The honest and simulated committed-circuit transcripts induce exactly the real and random vector-DDH distinguishing experiments with an explicit test. -/
theorem Foundations.CommittedCircuitVector.ddh_transcript_reduction (hg : Function.Injective (fun a : ZMod q => a • g)) (x : Assignment q n)
    (F : Gates q n m V) (hx : Rel x F) (c : C) (D : ((Aux G m × Image G V m) × Extended q (n+1) m) → PMF Bool) :
    let P := protocol (V:=V) ι g
    let test := fun a => auxTest (inner ι g) F c D (shift (fun i => x (F.left i) • g) a)
    (P.view x F c).bind D = (dhPads (q:=q) g).bind test ∧
      (P.sim F c).bind D = (dummyAux g F).bind test := by
  sorry
