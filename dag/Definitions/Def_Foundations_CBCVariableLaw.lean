import Definitions.Def_Foundations_CBCVariablePhases
import Definitions.Def_Foundations_CBCOracleTagLaw

/-! # The CBC oracle routine queries exactly the chained inputs of an arbitrary admitted multi-block message -/
namespace Foundations.CBCVariableLaw
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MRoutine
open ElGamalM EtMM EtMR CTRR
open CBCOracleTagTape (W last start reject)
open CBCVariablePhases (params prog)
open CBCOracleTagLaw (rounds)

def answer (n L : ℕ) (hn : 0<n) (f : W → W) (q : W) :=
  if CBCVariableGate.admits n L q.length then CBCTagTape.digest f (List.replicate n false) (ANSIRawMachine.chunk n hn q) else []

theorem law (n L : ℕ) (hn : 0<n) (f : W → W) (hf : ∀ x : W,x.length=n → (f x).length=n) (q : W) (u : Unit) :
    ProbOracleComp.runWith (PRF.evalOracle n (fun x => PMF.pure (f x)))
      (prog n L (G Mc0 q (lv [] [true]))) u=PMF.pure (G Mc0 q (lv (answer n L hn f q) [true]),u) := by
  let p := params n L
  rw [prog,ProbOracleComp.runWith_bind,ProbOracleComp.runWith_bind,ProbOracleComp.runWith_pure,PMF.pure_bind]
  dsimp only
  rw [eT_out,eT_in,G_zero,update_G,runWith_vF _ _ (CBCVariableGate.flags ..).2]
  change (PMF.pure (G Mc0 q ((CBCVariableGate.init n (n*L)).run (W1 p q)),u)).bind _=_
  rw [CBCVariableGate.run_init _ _ _ _ ((CBCVariablePhases.len_bound n L).trans (maxL_le_Lq p)),PMF.pure_bind]
  dsimp only
  rw [ProbOracleComp.runWith_bind]
  by_cases h : CBCVariableGate.admits n L q.length
  · obtain ⟨flat,hw,cnt⟩ := ANSIRawMachine.chunks n hn q h.2
    have bound := (Nat.div_le_div_right h.1).trans_eq (Nat.mul_div_cancel_left _ hn)
    simp only [h,ite_true,answer,start]
    simpa only [flat] using rounds p n hn f hf q q L _ hw (cnt.le.trans bound) (List.replicate n false) [] u
  · simp only [h,ite_false,answer,reject]
    exact rounds p n hn f hf q [] L [] (by simp) (by simp) [] [] u

end Foundations.CBCVariableLaw
