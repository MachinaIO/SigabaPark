import Definitions.Def_Foundations_SigmaOrRawOpen
import Definitions.Def_Foundations_SigmaOrRawResponse

namespace Foundations.SigmaOrRawAnswerGate
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib GlueP GGMHM ShamirRoot
open Yao.PrepWriter Cascade.PacketRoute SigmaActiveFiveGame
abbrev W := List Bool
def accept (N : ℕ) := tuple [field N 5,cat (lit [false]) (field N 6)]
def gate (N : ℕ) : ℕ → Writer
  | 0 => SigmaOrRawOpen.noReply N
  | k+1 =>
    let no := SigmaOrRawOpen.noReply N
    test 2 0 no (test 1 k no (blank 3 no (test 4 0 (accept N) no)))
noncomputable def stage (N T : ℕ) := route N [1,2,3,4,5,6] (gate N T)
def out (T : ℕ) (b : Bool) (s : Bank) (raw slot z bank : W) :=
  if b || decide (T≤s.length) || raw.isEmpty || !(hd slot) then encodeTuple [[],b::pack s]
  else encodeTuple [z,false::bank]
theorem law (N T : ℕ) (b : Bool) (s : Bank) (raw slot z bank : W)
    (cap : (encodeTuple [unary s.length,b::pack s,raw,slot,z,bank]).length≤N) :
    (stage N T).M.run (encodeTuple [unary s.length,b::pack s,raw,slot,z,bank])=PMF.pure (out T b s raw slot z bank) := by
  let ws := [unary s.length,b::pack s,raw,slot,z,bank]
  have hc := List.take_of_length_le ((field_len ws (b::pack s) (by simp [ws])).trans cap)
  have hz := List.take_of_length_le ((field_len ws z (by simp [ws])).trans cap)
  have hb := List.take_of_length_le ((field_len ws bank (by simp [ws])).trans cap)
  rw [stage,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl cap]
  cases T with
  | zero => simp [out,gate,SigmaOrRawOpen.noReply,value_tuple,field,slice,lit,env,port,ld,updApp,hc]
  | succ k =>
    have t := SigmaOrRawOpen.selector s.length k
    cases b <;> by_cases full : k<s.length <;> cases raw <;> cases bit : hd slot <;>
      simp [out,gate,accept,SigmaOrRawOpen.noReply,Yao.PrepWriter.test,blank,value_tuple,field,slice,lit,cat,env,port,ld,updApp,hc,hz,hb,
        t,bit,show k+1≤s.length ↔ k<s.length by omega,full]
end Foundations.SigmaOrRawAnswerGate
