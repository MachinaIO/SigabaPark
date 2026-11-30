import Definitions.Def_Foundations_SigChallengeIDResponseCalls

/-! # Clock and control states of the complete signing port -/
namespace Foundations.SigChallengeIDResponseCost
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MRoutine ElGamalM GlueP GGMHM
open SigChallengeIDResponsePacket (start finish load widthP wire)
open SigChallengeIDResponsePort (bound port)

def count (n L B : ℕ) := SigChallengeIDDispatchCost.count n B+8*n+L+32

theorem prep_size (n L B : ℕ) : (start n L B).pcount≤count n L B := by
  have h := (SigChallengeIDDispatchCost.shape false n B).2.2
  simp [start,load,widthP,wire,Prog.nop,pcount,pcount_dropL,pcount_frmN,DHM.pcount_emitW,unary,count]
  omega

theorem states {ops : ℕ} (op : Fin ops) (P F : Prog 24) (Q L B : ℕ) :
    Fintype.card (SigChallengeIDOptionalQuery.routine op P F Q L B).State =
      P.size+(1+(12+(Prog.nop (20:Fin 24)).size))+F.size := by
  have opt (α : Type) [Finite α] : Nat.card (Option α)=Nat.card α+1 := by
    letI := Fintype.ofFinite α
    simp [Nat.card_eq_fintype_card]
  rw [SigChallengeIDOptionalQuery.routine,states_fwdF,Nat.card_sum,Nat.card_sum,opt,Nat.card_sum,
    natCard_queryPhase,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,
    XProg.card_state,XProg.card_state,XProg.card_state]
  simp only [XProg.size];omega

theorem resources {ops : ℕ} (op : Fin ops) (n L B : ℕ) :
    let C := count n L B
    let V := bound n L B
    (port op n L B).time≤RejectionForward.work C V+
      (max (queryTime n L) (RejectionForward.work 1 V)+1)+RejectionForward.work 5 V ∧
    Fintype.card (port op n L B).State≤60*(C+6)+13 := by
  intro C V
  have hc : (start n L B).pcount≤C := prep_size n L B
  have hcost : RejectionForward.work (start n L B).pcount V ≤ RejectionForward.work C V :=
    Nat.mul_le_mul hc (by omega)
  have hf : finish.pcount=5 := rfl
  have hn : (Prog.nop (20:Fin 24)).pcount=1 := rfl
  have h₁ := DHM.size_le_of_loopFree (SigChallengeIDResponsePacket.flags n L B).1
  have h₂ := DHM.size_le_of_loopFree SigChallengeIDResponsePacket.finish_flags.1
  have h₃ := DHM.size_le_of_loopFree (show (Prog.nop (20:Fin 24)).LoopFree from trivial)
  constructor
  · change RejectionForward.work (start n L B).pcount V+_+_≤_;gcongr <;> exact le_rfl
  · rw [port,states]
    rw [hf] at h₂;rw [hn] at h₃;omega

end Foundations.SigChallengeIDResponseCost
