import Definitions.Def_Foundations_IDSessionHandler
/-! # Clock and finite control for the complete forwarding and continuation engine -/
namespace Foundations.IDSessionCost
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing EtMR MRoutine ElGamalM
def time (D P : Machine) (T B lim : ℕ) :=
  let work := fun k => k*(2*(B+k)+5)
  takeTime T+work (10*B+4)+30*D.cost^2+work 1+
    work (lim+1)+4*B+3*lim+14+work (10*B+10)+30*P.cost^2+work (40*(B+1)+20)
def states (D P : Machine) (T B lim : ℕ) :=
  2*T+30+60*(10*B+4)+20*D.cost^2+60+(60*(lim+1)+16)+60*(10*B+10)+20*P.cost^2+60*(40*(B+1)+20)
theorem resources {ops : ℕ} (M D P : Machine) (hd : D.tapes≤M.tapes) (hp : P.tapes≤M.tapes)
    (op : Fin ops) (T S lim : ℕ) :
    let B := IDSessionEngine.width D P T S lim
    let F := IDSessionHandler.machine M D P hd hp op T S lim
    F.time≤time D P T B lim ∧ Fintype.card F.State≤states D P T B lim := by
  intro B F
  have ts (p : Prog 42) (lf : p.LoopFree) (k : ℕ) (h : p.pcount≤k) :
      p.timeBoundT (fun _ => B)≤k*(2*(B+k)+5) := (timeBoundT_le_pcount p lf _ (fun _ => le_rfl)).trans
        (Nat.mul_le_mul h (by omega))
  have cs (p : Prog 42) (lf : p.LoopFree) (k : ℕ) (h : p.pcount≤k) :
      p.size≤60*k := (DHM.size_le_of_loopFree lf).trans (Nat.mul_le_mul_left _ h)
  have st := GGMRoutine.pcount_stA B
  have ready := IDContinuationTapes.count B
  have back := IDReturnFrames.count B
  have one : IDDispatchCall.copyPort.pcount=1 := rfl
  have timed := IDOptionalPort.routed_resources M op B lim
  obtain ⟨rt,rs⟩ := timed
  change IDOptionalPort.ticks B lim ≤ _ at rt
  constructor
  · change IDSessionEngine.clock D P T B lim ≤ _
    unfold IDSessionEngine.clock IDContinuationPort.clock IDContinuationRun.clock time
    dsimp only
    have := ts _ (GGMRoutine.lf_stA B) _ st.le
    have := ts _ (show IDDispatchCall.copyPort.LoopFree from trivial) _ one.le
    have := ts _ (IDContinuationTapes.shape B).1 _ ready.le
    have := ts _ (IDReturnFrames.shape B).1 _ back
    have := GGMRoutine.machTime_le' D
    have := GGMRoutine.machTime_le' P
    omega
  · unfold F IDSessionHandler.machine
    rw [states_fwdF] at rs ⊢
    have ds := MRoutine.natCard_machPhase D
    have ps := MRoutine.natCard_machPhase P
    have dt := machStates_le D
    have pt := machStates_le P
    have t := natCard_takePhase T
    simp only [Nat.card_sum] at ds ps t
    have := cs _ (GGMRoutine.lf_stA B) _ st.le
    have := cs _ (show IDDispatchCall.copyPort.LoopFree from trivial) _ one.le
    have := cs _ (IDContinuationTapes.shape B).1 _ ready.le
    have := cs _ (IDReturnFrames.shape B).1 _ back
    change Nat.card _ ≤ states D P T B lim
    simp only [Nat.card_sum,natCard_prog,states]
    dsimp only [B] at *
    omega
end Foundations.IDSessionCost
