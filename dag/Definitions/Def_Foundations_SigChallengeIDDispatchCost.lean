import Definitions.Def_Foundations_SigChallengeIDPacketDispatch
import Definitions.Def_Foundations_HashSign_SCostKit

/-! # Cost of compiled packet dispatch and of the enclosing inliner -/
namespace Foundations.SigChallengeIDDispatchCost
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing Cslib MRoutine ElGamalM
open SigChallengeIDPacketRetirement
open SigChallengeIDControlPorts (W)

private theorem mapped {a b : ℕ} (f : Fin a → Fin b) (P : Prog a) :
    ((P.map f).LoopFree ↔ P.LoopFree) ∧ (P.map f).coinFreeB=P.coinFreeB ∧ (P.map f).pcount=P.pcount := by
  induction P <;> simp_all [Prog.map,LoopFree,coinFreeB,pcount]

def count (n B : ℕ) := (B+2)*(14*n+26*B+240)

theorem shape (ver : Bool) (n B : ℕ) :
    (dispatch ver n B).LoopFree ∧ (dispatch ver n B).CoinFree ∧ (dispatch ver n B).pcount≤count n B := by
  have a := SigChallengeIDJournalFrame.unpack_shape B
  have b := SigChallengeIDJournalFrame.put_shape B
  have c := SigChallengeIDRequestPacket.resources B
  have d := SigChallengeIDVerifierRetirePort.flags n B
  have e := SigChallengeIDSlotClosing.shape B
  have splitCount := SigChallengeIDJournalFrame.count B
  have cv := SigChallengeIDVerifierRetirePort.size n B
  have cp := SigChallengeIDSlotClosing.size B
  have lf {a b : ℕ} (f : Fin a → Fin b) (P : Prog a) := (mapped f P).1
  have cf {a b : ℕ} (f : Fin a → Fin b) (P : Prog a) := (mapped f P).2.1
  have sizes {a b : ℕ} (f : Fin a → Fin b) (P : Prog a) := (mapped f P).2.2
  cases ver <;> refine ⟨?_,?_,?_⟩
  all_goals first
    | solve | simp [dispatch,prep,gate,branch,closeP,returnP,takeP,reject,LoopFree,lf,a.1,b.1,c.1,d.1,e.1]
    | solve | simp only [CoinFree] at *;simp [dispatch,prep,gate,branch,closeP,returnP,takeP,reject,coinFreeB,cf,a.2,b.2,c.2.1,d.2,e.2]
    | simp [dispatch,prep,gate,branch,closeP,returnP,takeP,reject,pcount,sizes,count];have := c.2.2;nlinarith

noncomputable def routine (ops : ℕ) (ver : Bool) (n B : ℕ) :=
  fwdF (liftOps (ops':=ops) (XProg.prog (dispatch ver n B)).compile) (RejectionForward.work (count n B) B)

theorem resources (ops : ℕ) (ver : Bool) (n B : ℕ) :
    (routine ops ver n B).time=RejectionForward.work (count n B) B ∧
    Fintype.card (routine ops ver n B).State≤60*count n B := by
  refine ⟨rfl,?_⟩
  rw [routine,states_fwdF,Nat.card_eq_fintype_card,XProg.card_state]
  exact (DHM.size_le_of_loopFree (shape ver n B).1).trans (Nat.mul_le_mul_left _ (shape ver n B).2.2)

noncomputable def units {ops : ℕ} (H : Fin 8 → Relay.FwdRoutine 24 ops) (L : ℕ) :=
  1+L+(∑ i,(H i).time)+(∑ i,Fintype.card (H i).State)

theorem host_cost {ops : ℕ} (A : Machine 5) (R V N : ℕ)
    (H : Fin 8 → Relay.FwdRoutine 24 ops) (L : ℕ) :
    (SigChallengeIDNativeHost.host A R V N H [] L).cost ≤
      HashSignS.factK 8 ops (3^21+1)*(units H L)^20*(4*(V+N+QFetchU.factor 5 0 R*A.cost+39)^7) := by
  let Y := units H L
  have y : 1≤Y := by dsimp [Y,units];omega
  have big : Y≤(3^21+1)*Y^4 := (Nat.le_self_pow (by decide) _).trans (Nat.le_mul_of_pos_left _ (by positivity))
  have mul := HashSignS.factor_gen H (∑ i,(H i).time) L 0 (3^21+1) Y y
    ((show _≤Y by dsimp [Y,units];omega).trans big)
    ((show _≤Y by dsimp [Y,units];omega).trans big)
    ((show _≤Y by dsimp [Y,units];omega).trans big) (by omega)
    (by have hy := Nat.one_le_pow 4 Y y;nlinarith)
  exact (SigChallengeIDNativeHost.costed A R V N H [] L).trans (Nat.mul_le_mul_right _ mul)

end Foundations.SigChallengeIDDispatchCost
