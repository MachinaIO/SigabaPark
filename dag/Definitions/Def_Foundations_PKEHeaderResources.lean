import Definitions.Def_Foundations_PKEHeaderProgramCost
import Definitions.Def_Foundations_PKEHeaderFamily
import Definitions.Def_Foundations_PKE_HybridRoutineFamily

/-! Explicit uniform state and time bounds for each of the four forwarding routines. -/
namespace Foundations.PKE.HeaderBudget
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing Cslib ElGamalM EtMR MRoutine
open HeaderDriver HeaderGate

def clockBound (n B : ℕ) := n*(2*(B+n)+5)
theorem clock_le (P : Prog 42) (h : P.LoopFree) (n B : ℕ) (hn : P.pcount≤n) :
    timeBoundT P (fun _ => B)≤clockBound n B := by
  apply (timeBoundT_le_pcount _ h (fun _ => B) (fun _ => le_rfl)).trans
  unfold clockBound;gcongr

def routBound (Q B C a b : ℕ) := 2*Q+24+60*a+60*b+takeTime Q+clockBound a B+queryTime B C+clockBound b B+2

theorem routine_le (M : Machine) (o : Fin 2) (P V : Prog 42) (hp : P.LoopFree) (hv : V.LoopFree)
    (Q B C a b : ℕ) (ha : P.pcount≤a) (hb : V.pcount≤b) :
    let R := HeaderForwardCore.routine M o P V Q B C
    Fintype.card R.State+R.time≤routBound Q B C a b := by
  have sc : Fintype.card (HeaderForwardCore.routine M o P V Q B C).State=2*Q+24+P.size+V.size := by
    unfold HeaderForwardCore.routine HeaderForwardCore.body HeaderForwardCore.path
    rw [states_fwdF,Nat.card_sum,Nat.card_sum,natCard_takePhase,natCard_prog,natCard_option',
      Nat.card_sum,Nat.card_sum,natCard_queryPhase,natCard_prog,show Nat.card Unit=1 by simp]
    omega
  dsimp only
  rw [sc]
  change _+(takeTime Q+timeBoundT P _+(queryTime B C+timeBoundT V _+1+1))≤_
  have := (ElGamalE.size_le_pcount P hp).trans (Nat.mul_le_mul_left 60 ha)
  have := (ElGamalE.size_le_pcount V hv).trans (Nat.mul_le_mul_left 60 hb)
  have := clock_le P hp a B ha
  have := clock_le V hv b B hb
  unfold routBound;omega

def encBudget (D T C Q : ℕ) :=
  let N := storeCap D T C Q
  routBound Q (HeaderEncCall.capacity N Q D C) C
    (guardBound D Q N T C+150*Q+C+200) (60*N+24*C+18*D+150)

def decBudget (D T C Q : ℕ) :=
  let N := storeCap D T C Q
  routBound Q (HeaderEncCall.capacity N Q D C) C
    (guardBound D Q N T C+25*N+35*Q+C+2*(T*(8*(2*C+2*D+3)+8)+4)+360)
    (5*((C+1)*C)+9*(C+1)+2*D+100)

theorem enc_resource (M : Machine) (p : Params) (D T C Q : ℕ) (single : Bool) :
    let R := HeaderEncCall.machine M p D T C Q single
    Fintype.card R.State+R.time≤encBudget D T C Q := by
  apply routine_le _ _ _ _ (HeaderEncCall.prep_flags ..).1 (HeaderEncCall.save_flags ..).1
  · have := guard_count p D Q (storeCap D T C Q) T C true single
    have := enc_pre Q C
    have := pcount_keepP [2]
    simp only [HeaderEncCall.prep,pcount];omega
  · exact enc_post ..

theorem dec_resource (M : Machine) (p : Params) (D T C Q : ℕ) (single : Bool) :
    let R := HeaderDecCall.machine M p D T C Q single
    Fintype.card R.State+R.time≤decBudget D T C Q := by
  apply routine_le _ _ _ _ (HeaderDecCall.prep_flags ..).1 (HeaderDecReturn.flags ..).1
  · have := guard_count p D Q (storeCap D T C Q) T C false single
    have := dec_pre (storeCap D T C Q) Q C D T
    have := pcount_keepP [2]
    simp only [HeaderDecCall.prep,pcount];omega
  · exact dec_post ..

def fetchBudget (w N : ℕ) := let n := 42*N+2*w+100;60*n+2+clockBound n N
theorem fetch_resource (M : Machine) (p : Params) (N : ℕ) :
    Fintype.card (fetch M p N).State+(fetch M p N).time≤fetchBudget (paramsWord p).length N := by
  have hf := (fetch_flags (paramsWord p) N).1
  have hc := fetch_count (paramsWord p) N
  have := (ElGamalE.size_le_pcount _ hf).trans (Nat.mul_le_mul_left 60 hc)
  have := clock_le _ hf _ N hc
  unfold fetch
  rw [states_fwdF,natCard_prog]
  change _+timeBoundT _ (fun _ => N)≤_
  dsimp only [fetchBudget];omega

def setupBudget (D T C Q : ℕ) :=
  let n := 31*(Q+2)+70
  2*Q+10+60*n+takeTime Q+clockBound n (setupCap D T C Q)
theorem setup_resource (M : Machine) (D T C Q : ℕ) :
    Fintype.card (setup M D T C Q).State+(setup M D T C Q).time≤setupBudget D T C Q := by
  apply (Nat.add_le_add (HybridRelay.initRoutine_states M 0 Q (setupCap D T C Q))
    (HybridRelay.initRoutine_clock M 0 Q (setupCap D T C Q))).trans_eq
  dsimp [setupBudget,clockBound]
  ring

end Foundations.PKE.HeaderBudget
