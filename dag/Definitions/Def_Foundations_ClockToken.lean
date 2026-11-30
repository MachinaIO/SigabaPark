import Definitions.Def_Foundations_ClockOTP
import Definitions.Def_Foundations_ShamirQuotient
import Definitions.Def_Foundations_PRFOutputBlocksGenerator
/-! Boneh–Shoup §18.5.1, p. 736. A w-bit timestamp followed by the secret key is the sole input. A fixed runtime divisor is appended, the binary division subroutine computes floor(t/30), and the slot and key are framed as a request to the supplied PRF implementation. The PRF input width is the divider output width 2w+2. -/
namespace Foundations.ClockToken
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Turing MultiTapeTM GlueP GGMHM ElGamalM
open PRFOutputBlocks.Generator
abbrev Word := List Bool
def prepP (w κ : ℕ) : Prog 42 :=
  mvL 1 0 w ⨾ NumberKit.emitW 1 (toBits w 30) ⨾ frmN 41 1 (2*w) ⨾ frmN 41 0 κ
def sendP (pw : Word) (d κ : ℕ) : Prog 42 :=
  putW 41 (frame pw) ⨾ mvL 1 0 (2*d+1) ⨾ mvL 41 0 (2*κ+1) ⨾ mvL 41 1 (2*d+1)
def divCap (w κ : ℕ) := 4*w+2*κ+2
def sendCap (d κ : ℕ) := 2*d+2*κ+2
noncomputable def prep (w κ : ℕ) := boundedM (prepP w κ) (w+κ)
noncomputable def send (pw : Word) (d κ : ℕ) := boundedM (sendP pw d κ) (sendCap d κ)
noncomputable def slotM (w κ : ℕ) :=
  (prep w κ).andThenLin (Carry.onFirst (ShamirQuotient.machine w) (divCap w κ))
noncomputable def callM (p : PRF.Params) (I : Impl PRF.sig) :=
  (send (PRF.paramsWord p) p.inLen p.keyLen).andThenLin (evaluator I)
noncomputable def token (w : ℕ) (p : PRF.Params) (I : Impl PRF.sig) := (slotM w p.keyLen).andThenLin (callM p I)

theorem ps (w κ : ℕ) : (prepP w κ).LoopFree ∧ (prepP w κ).CoinFree := by
  refine ⟨⟨lf_mvL ..,?_,lf_frmN ..,lf_frmN ..⟩,?_⟩
  · exact DHM.lf_emitW .. 
  · exact SchnorrM.SchnorrImpl.cf_seq (cf_mvL ..) (SchnorrM.SchnorrImpl.cf_seq (NumberKit.coinFree_emitW ..) (SchnorrM.SchnorrImpl.cf_seq (cf_frmN ..) (cf_frmN ..)))
theorem ss (pw : Word) (d κ : ℕ) : (sendP pw d κ).LoopFree ∧ (sendP pw d κ).CoinFree := by
  exact ⟨⟨loopFree_putW ..,lf_mvL ..,lf_mvL ..,lf_mvL ..⟩,
    SchnorrM.SchnorrImpl.cf_seq (coinFree_putW ..) (SchnorrM.SchnorrImpl.cf_seq (cf_mvL ..)
      (SchnorrM.SchnorrImpl.cf_seq (cf_mvL ..) (cf_mvL ..)))⟩

theorem prep_run (w κ t : ℕ) (k : Word) (hk : k.length=κ) :
    (prep w κ).run (toBits w t ++ k) = PMF.pure (frame (toBits w t ++ toBits w 30) ++ frame k) := by
  rw [prep,run_boundedM _ (ps ..).1 (ps ..).2,List.take_of_length_le (by simp [hk])]
  have take (x : Word) (h : x.length=w) : (x++k).take w=x := by rw [← h,List.take_left]
  have drop (x : Word) (h : x.length=w) : (x++k).drop w=k := by rw [← h,List.drop_left]
  simp [prepP,run_seq,run_mvL (show (1:Fin 42)≠0 by decide),NumberKit.run_emitW,
    run_frmN (show (41:Fin 42)≠1 by decide),run_frmN (show (41:Fin 42)≠0 by decide),
    inputStore,take _ (length_toBits ..),drop _ (length_toBits ..),hk,two_mul]

theorem send_run (pw x k : Word) (d κ : ℕ) (hx : x.length=d) (hk : k.length=κ) :
    (send pw d κ).run (frame x ++ frame k) = PMF.pure (encodeTuple [pw,k,x]) := by
  have a : (frame x).length=2*d+1 := by simp [hx]
  have b : (frame k).length=2*κ+1 := by simp [hk]
  rw [send,run_boundedM _ (ss ..).1 (ss ..).2,List.take_of_length_le (by simp [sendCap,hk,hx];omega)]
  simp [sendP,run_seq,run_putW,run_mvL (show (1:Fin 42)≠0 by decide),
    run_mvL (show (41:Fin 42)≠0 by decide),run_mvL (show (41:Fin 42)≠1 by decide),
    inputStore,←a,←b,encodeTuple_cons,encodeTuple_nil,List.append_assoc]
  simp [List.take_of_length_le (show (frame k).length ≤ 2*k.length+1 by simp),List.take_of_length_le (show (frame x).length ≤ 2*x.length+1 by simp)]

theorem slot_run (w κ t : ℕ) (k : Word) (hk : k.length=κ) (ht : t<2^w) (hd : 30<2^w) :
    (slotM w κ).run (toBits w t ++ k) = PMF.pure (frame (toBits (ShamirQuotient.K w) (ClockOTP.slot t)) ++ frame k) := by
  rw [slotM,Machine.run_andThenLin,prep_run _ _ _ _ hk,PMF.pure_bind,Carry.run_onFirst _ _ _ _
    (by simp [divCap,hk];omega),ShamirQuotient.run_machine _ _ _ ht hd (by decide),PMF.pure_map]
  rfl
theorem call_run (p : PRF.Params) (I : Impl PRF.sig) (k x : Word) (hk : k.length=p.keyLen)
    (hx : x.length=p.inLen) :
    (callM p I).run (frame x ++ frame k) = PRF.eval p I k x := by
  rw [callM,Machine.run_andThenLin,send_run _ _ _ _ _ hx hk,PMF.pure_bind]
  exact evaluator_run .. 
theorem law (w : ℕ) (p : PRF.Params) (I : Impl PRF.sig) (hw : ShamirQuotient.K w=p.inLen)
    (t : ℕ) (k : Word) (hk : k.length=p.keyLen) (ht : t<2^w) (hd : 30<2^w) :
    (token w p I).run (toBits w t ++ k) = PRF.eval p I k (toBits p.inLen (ClockOTP.slot t)) := by
  rw [token,Machine.run_andThenLin,slot_run w _ t k hk ht hd,PMF.pure_bind,hw,call_run _ _ _ _ hk (by simp)]

def wire (n count : ℕ) := (GGMHM.KM+6*3^42*65*241)*(n+count+2)^2
def slotBound (w κ : ℕ) := 500000*wire (w+κ) (prepP w κ).pcount *
    (Carry.onFirstFactor (divCap w κ)*ShamirQuotient.bound w)
def callBound (p : PRF.Params) (c : ℕ) := 500000*wire (sendCap p.inLen p.keyLen) (sendP (PRF.paramsWord p) p.inLen p.keyLen).pcount*
  RevocationTree.Call.singleCost c
theorem slot_cost (w κ : ℕ) : (slotM w κ).cost ≤ slotBound w κ := by
  apply (Machine.cost_andThenLin_le_mul ..).trans
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (cost_boundedM_le _ (ps ..).1 _))
    ((Carry.cost_onFirst_le ..).trans (Nat.mul_le_mul_left _ (ShamirQuotient.cost ..)))
theorem call_cost (p : PRF.Params) (I : Impl PRF.sig) :
    (callM p I).cost ≤ callBound p (I.machine PRF.Alg.eval).cost := by
  apply (Machine.cost_andThenLin_le_mul ..).trans
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (cost_boundedM_le _ (ss ..).1 _)) (RevocationTree.Call.single_cost _)
theorem cost (w : ℕ) (p : PRF.Params) (I : Impl PRF.sig) :
    (token w p I).cost ≤ 500000*slotBound w p.keyLen*callBound p (I.machine PRF.Alg.eval).cost :=
  (Machine.cost_andThenLin_le_mul ..).trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ (slot_cost ..)) (call_cost ..))
end Foundations.ClockToken
