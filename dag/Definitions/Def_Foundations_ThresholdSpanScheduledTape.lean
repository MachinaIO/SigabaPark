import Definitions.Def_Foundations_ThresholdSpanRoundState
import Definitions.Def_Foundations_Cascade_PacketBranch
/-! A countdown selects the forward or reverse physical transition without
changing the width of the state. -/
set_option maxHeartbeats 1200000
namespace Foundations.ThresholdSpanScheduledTape
open SigabaNeo SigabaNeo.Lattices.Algo Cslib CurveField ShamirRoot RSAHashWires RSAHashStages
open ThresholdSpanBufferTape ThresholdSpanRoundState ThresholdSpanPackedRows
open PrimeShamirTapeSchemes (pack)
variable {q m n : ℕ} [Fact q.Prime]
def fields (s : State q m n) := [data s.live,data s.history,[s.ok],pack (W q) s.x]
def sizes (q m n : ℕ) := [rowBytes q m n,rowBytes q m n,1,W q*n]
theorem lengths (s : State q m n) : (fields s).map List.length=sizes q m n := by
  simp [fields,sizes,rowBytes,data]
noncomputable def fw (q m n : ℕ) := seq
  (save (sizes q m n) (tuple [.reg 0,.reg 1]) (ThresholdSpanBufferTape.forward q m n))
  (route (bytes (fSizes q m n)::sizes q m n) (.cat (.reg 0) (tuple [.reg 3,.reg 4])))
noncomputable def bw (q m n : ℕ) [Fact q.Prime] := seq
  (save (sizes q m n) (tuple [.reg 1,.reg 2,.reg 3]) (ThresholdSpanBufferTape.backward q m n))
  (route (bytes (bSizes q m n)::sizes q m n) (.cat (.framed (.reg 1)) (.reg 0)))
theorem fw_run (s : State q m n) : (fw q m n).M.run (encodeTuple (fields s))=PMF.pure (encodeTuple (fields (fwd s))) := by
  have h := save_run _ (tuple [.reg 0,.reg 1]) _ _ _ (lengths s) (by
    simp only [eval_tuple,List.map_cons,List.map_nil,eval]
    exact forward_run s.live s.history)
  rw [fw,followed _ _ _ _ h,route_run _ _ _ (by simp [lengths,enc_len,rowBytes,data,fSizes])]
  simp [fields,fwd,eval,eval_tuple,←GGMHM.encodeTuple_append']
theorem bw_run (s : State q m n) : (bw q m n).M.run (encodeTuple (fields s))=PMF.pure (encodeTuple (fields (rev s))) := by
  have h := save_run _ (tuple [.reg 1,.reg 2,.reg 3]) _ _ _ (lengths s) (by
    simp only [eval_tuple,List.map_cons,List.map_nil,eval]
    exact backward_run s.history s.ok s.x)
  rw [bw,followed _ _ _ _ h,route_run _ _ _ (by simp [lengths,enc_len,rowBytes,data,bSizes])]
  rfl
def timer (M k : ℕ) := List.replicate k true++List.replicate (M-k) false
theorem timer_len {M k : ℕ} (h : k≤M) : (timer M k).length=M := by simp [timer];omega
theorem timer_step (m k : ℕ) (h : k≤m+1) : (timer (m+1) k).drop 1++[false]=timer (m+1) (k-1) := by
  cases k with
  | zero => simp only [timer,List.replicate_zero,List.nil_append,Nat.sub_zero,Nat.zero_sub];rw [List.replicate_succ, List.drop_succ_cons,List.drop_zero,←List.replicate_succ'];rfl
  | succ k =>
    rw [timer,List.replicate_succ,List.cons_append,List.drop_succ_cons,List.drop_zero]
    simp only [timer,Nat.add_one_sub_one,List.append_assoc]
    rw [←List.replicate_succ'];congr 2;omega
def encoded (z : ℕ × State q m n) := encodeTuple [timer (m+1) z.1,encodeTuple (fields z.2)]
def sizeWord (q m n : ℕ) := bytes [m+1,bytes (sizes q m n)]
theorem enc_length (z : ℕ × State q m n) (hz : z.1≤m+1) : (encoded z).length=sizeWord q m n := by
  simp [encoded,sizeWord,enc_len,lengths,timer_len hz]

open Yao.PrepWriter GlueP Cascade.PacketRoute in
noncomputable def prepare (q m n : ℕ) :=
  let D := sizeWord q m n
  let x := field D 2
  Cascade.PacketRoute.route D [1,2] (Yao.PrepWriter.tuple [Yao.PrepWriter.tuple
    [x,x,test 1 0 (lit []) (lit [true])],cat (slice 1 1 (m+1)) (lit [false])])
open Yao.PrepWriter GlueP Cascade.PacketRoute in
noncomputable def swap (D : ℕ) := Cascade.PacketRoute.route D [1,2] (Yao.PrepWriter.tuple [field D 2,field D 1])
noncomputable def micro (q m n : ℕ) [Fact q.Prime] :=
  Cascade.PacketChain.carry (prepare q m n) (fun D => Cascade.PacketBranch.stage D (fw q m n) (bw q m n)) swap
open Yao.PrepWriter GlueP Cascade.PacketRoute in
theorem swap_run (D : ℕ) (a b : Word) (h : (encodeTuple [a,b]).length≤D) :
    (swap D).M.run (encodeTuple [a,b])=PMF.pure (encodeTuple [b,a]) := by
  rw [swap,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl h]
  have ha := (field_len _ a (by simp)).trans h
  have hb := (field_len _ b (by simp)).trans h
  simp (config:={decide:=true}) [value_tuple,field,slice,env,ld,port,updApp,Function.update_apply,List.take_of_length_le ha,List.take_of_length_le hb]
open Yao.PrepWriter GlueP Cascade.PacketRoute in
theorem micro_run (k : ℕ) (s : State q m n) (hk : k≤m+1) :
    (micro q m n).M.run (encoded (k,s))=PMF.pure (encoded (tick (k,s))) := by
  let a := encodeTuple (fields s)
  let t := timer (m+1) k
  let flag : Word := if k=0 then [true] else []
  let next := if k=0 then rev s else fwd s
  have result : tick (k,s)=(k-1,next) := by cases k <;> rfl
  rw [result]
  have fit := (enc_length (k,s) hk).le
  have al := (field_len [t,a] a (by simp)).trans fit
  have head : SigabaNeo.Tape.hd t=decide (k≠0) := by cases k <;> simp [t,timer,List.replicate_succ,SigabaNeo.Tape.hd]
  have len := timer_len hk
  have branch (D : ℕ) (r : (encodeTuple [a,a,flag]).length≤D) :
      (Cascade.PacketBranch.stage D (fw q m n) (bw q m n)).M.run (encodeTuple [a,a,flag])=PMF.pure (encodeTuple (fields next)) := by
    apply (Cascade.PacketBranch.run_stage D (fw q m n) (bw q m n) a a flag r).trans
    by_cases z : k=0
    · simp only [flag,next,if_pos z,List.cons_ne_nil,if_false];exact bw_run s
    · simp only [flag,next,if_neg z,if_true];exact fw_run s
  unfold micro
  apply Cascade.PacketChain.pure_carry _ _ _ _ (encodeTuple [a,a,flag]) (encodeTuple (fields next)) [timer (m+1) (k-1)]
  · change (prepare q m n).M.run (encodeTuple [t,a])=_
    rw [prepare,route_run _ _ [t,a] _ (by unfold Reserved;decide) (by decide) (by decide) rfl fit]
    have lim : (t.drop 1).length≤m+1 := by simp [t,len]
    let e := env (ld [1,2] [t,a])
    have et : e 1=t := by rfl
    have ea : e 2=a := by rfl
    change PMF.pure ((Yao.PrepWriter.tuple _).value e)=_
    simp only [value_tuple,List.map_cons,List.map_nil,cat,lit,test,field,slice,ea,et,List.drop_zero,
      List.take_of_length_le al,List.take_of_length_le lim,head]
    rw [show t.drop 1++[false]=timer (m+1) (k-1) from timer_step m k hk]
    by_cases z : k=0 <;> simp [flag,z]
  · intro r
    exact branch _ ((field_len _ _ (List.Mem.head _)).trans r)
  · intro r
    exact swap_run _ _ _ r
end Foundations.ThresholdSpanScheduledTape
