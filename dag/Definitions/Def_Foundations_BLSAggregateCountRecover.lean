import Definitions.Def_Foundations_BLSAggregateCountRow
import Definitions.Def_Foundations_BLSAggregateRecoverCost

/-! # Recover an aggregate challenge using the row fold's unary multiplicity -/
namespace Foundations.BLSAggregateCountRecover
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Pairing
open ShamirRoot Cascade.PacketRoute Cascade.PacketChain Yao.PrepWriter
open BLSAggregateCountRow (tokens)
abbrev W := List Bool
def scan (w : ℕ) : ℕ → ℕ → Writer
  | 0,j => lit (toBits w j)
  | n+1,j => test 1 j (scan w n (j+1)) (lit (toBits w j))
theorem scan_value (w n j d : ℕ) (e : Env) (h : e 1=tokens d) (lo : j≤d) (hi : d≤j+n) :
    (scan w n j).value e=toBits w d := by
  induction n generalizing j with
  | zero => have eq : j=d := by omega
            simp [scan,lit,eq]
  | succ n ih =>
    by_cases hj : j=d
    · subst j
      simp [scan,test,h,tokens,lit,hd]
    · have diff : d-j=(d-j-1)+1 := by omega
      have head : hd ((e 1).drop j)=true := by
        rw [h,tokens,List.drop_replicate,diff,List.replicate_succ];rfl
      simp only [scan,test,head,ite_true]
      exact ih (j+1) (by omega) (by omega)
theorem scan_bound (w n j : ℕ) : (scan w n j).bound≤(n+1)*(2*w+j+n+7) := by
  induction n generalizing j with
  | zero => simp [scan,lit,length_toBits];omega
  | succ n ih =>
    have H := ih (j+1)
    simp only [scan,test,lit,length_toBits]
    nlinarith
variable (P : Certified.Params)
def writer (N B : ℕ) := tuple [scan (BLSAggregateRecover.width P) N 0,field B 2,field B 3]
noncomputable def prepare (N B : ℕ) := route B [1,2,3] (writer P N B)
theorem prepare_run (N B d : ℕ) (sig corr : W) (hd : d≤N) (h : (encodeTuple [tokens d,sig,corr]).length≤B) :
    (prepare P N B).M.run (encodeTuple [tokens d,sig,corr]) =
      PMF.pure (encodeTuple [BLSAggregateRecover.bits P d,sig,corr]) := by
  rw [prepare,route_run _ _ _ _ (by unfold GlueP.Reserved;decide) (by decide) (by decide) rfl h]
  have hs := (field_len _ sig (by simp)).trans h
  have hc := (field_len _ corr (by simp)).trans h
  simp (config:={decide:=true}) [writer,value_tuple,field,slice,env,port,GlueP.ld,GlueP.updApp,Function.update_apply,
    BLSAggregateRecover.bits,List.take_of_length_le hs,List.take_of_length_le hc]
  rw [scan_value _ _ _ d _ (by simp (config:={decide:=true}) [env,port,Function.update_apply]) (Nat.zero_le _) (by simpa using hd)]
noncomputable def machine (N B : ℕ) := chain (prepare P N B) (BLSAggregateRecover.machine P)
theorem run (N B d : ℕ) (sig corr : W) (hd : d≤N) (hq : N<P.val.q) (h : (encodeTuple [tokens d,sig,corr]).length≤B) :
    (machine P N B).M.run (encodeTuple [tokens d,sig,corr])=BLSAggregateUnmask.recover P d sig corr := by
  apply pure_chain _ _ _ _ (prepare_run P N B d sig corr hd h)
  exact BLSAggregateRecover.run P _ d sig corr (hd.trans_lt hq)
end Foundations.BLSAggregateCountRecover
