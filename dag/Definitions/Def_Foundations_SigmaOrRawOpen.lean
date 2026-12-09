import Definitions.Def_Foundations_SigmaOrRawCount

/-! Raw prover-open housekeeping. The handler keeps the encoded phase bit and
the whole tagged bank. It suppresses the reply on saturation or after begin. -/
namespace Foundations.SigmaOrRawOpen
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib GlueP GGMHM ShamirRoot
open Yao.PrepWriter Cascade.PacketRoute SigmaActiveFiveGame
abbrev W := List Bool
def noReply (N : ℕ) := tuple [lit [],field N 2]
def live (N : ℕ) := tuple [tuple [field N 1,field N 3],
  cat (field N 2) (framed (cat (lit [true]) (field N 4)))]
def dispatch (N : ℕ) : ℕ → Writer
  | 0 => noReply N
  | t+1 => test 2 0 (noReply N) (test 1 t (noReply N) (live N))
noncomputable def stage (N T : ℕ) := route N [1,2,3,4] (dispatch N T)
def reply (T : ℕ) (phase : Bool) (s : Bank) (t st : W) :=
  if phase || decide (T≤s.length) then encodeTuple [[],phase::pack s]
  else encodeTuple [encodeTuple [unary s.length,t],phase::pack (s++[some st])]
theorem selector (n j : ℕ) : hd ((unary n).drop j)=decide (j<n) := by
  change ((List.replicate n true).drop j).headD false=_
  rw [List.drop_replicate]
  cases e : n-j with
  | zero => simp [show ¬j<n by omega]
  | succ k => simp [List.replicate_succ,show j<n by omega]
theorem law (N T : ℕ) (phase : Bool) (s : Bank) (t st : W)
    (cap : (encodeTuple [unary s.length,phase::pack s,t,st]).length≤N) :
    (stage N T).M.run (encodeTuple [unary s.length,phase::pack s,t,st])=PMF.pure (reply T phase s t st) := by
  let ws := [unary s.length,phase::pack s,t,st]
  have hi := (field_len ws (unary s.length) (by simp [ws])).trans cap
  have hb := (field_len ws (phase::pack s) (by simp [ws])).trans cap
  have ht := (field_len ws t (by simp [ws])).trans cap
  have hs := (field_len ws st (by simp [ws])).trans cap
  rw [stage,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl cap]
  have cut := List.take_of_length_le hb
  cases T with
  | zero => simp [reply,dispatch,noReply,value_tuple,field,slice,lit,env,port,ld,updApp,List.take_of_length_le,cut]
  | succ T =>
    have test := selector s.length T
    cases phase <;> by_cases full : T<s.length <;>
      simp [reply,dispatch,noReply,live,Yao.PrepWriter.test,value_tuple,field,slice,framed,cat,lit,env,port,ld,updApp,
        List.take_of_length_le,hi,cut,ht,hs,test,full,hd,SigmaOrSessionWrite.snoc,show T+1≤s.length ↔ T<s.length by omega]
    all_goals simp_all [hd]
end Foundations.SigmaOrRawOpen
