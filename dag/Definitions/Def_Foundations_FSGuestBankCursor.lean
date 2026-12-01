import Definitions.Def_Foundations_FSGuestHashTape
import Definitions.Def_Foundations_FSChallengeSplice

/-! # Native cursor for the signature guest's two tapes of saved randomness
The signing bank uses framed variable-width packets. The challenge bank uses
the fork controller's flat bit-vector encoding. A consumed public hash appends
the queried address to the chronological transcript and increments the unary
index. Repeated or rejected queries use the supplied consumption flags. -/
namespace Foundations.FSGuestBankCursor
open Cslib SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing MultiTapeTM GlueP ElGamalM GGMHM
open Cascade.PacketRoute Yao.PrepWriter
abbrev W := List Bool
def flat {l : ℕ} (cs : List (BitString l)) := (cs.map List.ofFn).flatten
theorem controller {r l : ℕ} (v : Fin r → BitString l) : flat (List.ofFn v)=FSChallengeSplice.pack v := by
  simp [flat,FSChallengeSplice.pack,List.map_ofFn,Function.comp_def]
theorem bankHead {l : ℕ} (cs : List (BitString l)) (d : BitString l) :
    (if flat cs=[] then List.ofFn d else (flat cs).take l)=List.ofFn (cs.headD d) := by
  cases cs with
  | nil => simp [flat]
  | cons c cs =>
    cases l with
    | zero => simp [flat]
    | succ k =>
      have ne : List.ofFn c≠[] := fun h => by simpa using congrArg List.length h
      simp [flat,ne,List.take_left' (show (List.ofFn c).length=k+1 by simp)]
theorem bankTail {l : ℕ} (cs : List (BitString l)) : (flat cs).drop l=flat cs.tail := by
  cases cs <;> simp [flat,List.drop_left']
def ws (q : W) (tick fresh : Bool) (ss : List W) {l : ℕ} (cs : List (BitString l)) (d : BitString l) (log : List W) (i : ℕ) :=
  [q,[tick],[fresh],encodeTuple ss,flat cs,List.ofFn d,encodeTuple log,List.replicate i true]
def render (n l : ℕ) := tuple [field n 9,blank 5 (field n 6) (slice 5 0 l),
  test 2 0 (field n 8) (field n 4),test 3 0 (slice 5 l n) (field n 5),
  test 3 0 (cat (field n 7) (framed (field n 1))) (field n 7),
  test 3 0 (cat (lit [true]) (field n 10)) (field n 10)]
def code (n l : ℕ) : Prog 42 := .prim (.copy 8 4) ⨾ rdN 9 8 39 (n+1) ⨾ (render n l).code 0
noncomputable def machine (n l : ℕ) := parseM [1,2,3,4,5,6,7,10] (code n l) (n+1) (n+1)
theorem flags (n l : ℕ) : (code n l).LoopFree ∧ (code n l).CoinFree :=
  ⟨⟨trivial,lf_rdN ..,(render n l).lf _⟩,EtMR.cf_seq2 rfl (EtMR.cf_seq2 (cf_rdN ..) ((render n l).cf _))⟩
theorem law (n l : ℕ) (q : W) (tick fresh : Bool) (ss : List W) (cs : List (BitString l)) (d : BitString l) (log : List W) (i : ℕ)
    (fit : (encodeTuple (ws q tick fresh ss cs d log i)).length≤n) :
    (machine n l).run (encodeTuple (ws q tick fresh ss cs d log i))=PMF.pure (encodeTuple
      [ss.headD [],List.ofFn (cs.headD d),encodeTuple (if tick then ss.tail else ss),
       flat (if fresh then cs.tail else cs),encodeTuple (if fresh then log++[q] else log),
       List.replicate (if fresh then i+1 else i) true]) := by
  let xs := ws q tick fresh ss cs d log i
  have lim (v : W) (mem : v∈xs) := (field_len xs v mem).trans fit
  have ht := lim (encodeTuple ss) (by simp [xs,ws])
  have hc := lim (flat cs) (by simp [xs,ws])
  have hp := lim (List.ofFn d) (by simp [xs,ws])
  have hq := lim q (by simp [xs,ws])
  have hl := lim (encodeTuple log) (by simp [xs,ws])
  have hi := lim (List.replicate i true) (by simp [xs,ws])
  have hrest :=  (HashSignS.length_dropFrame_le (encodeTuple ss)).trans ht
  have ha := (FSTripleNormalize.head_le (encodeTuple ss)).trans ht
  have hdrop : ((flat cs).drop l).length≤n := by simp;omega
  have he : unframe (encodeTuple ss)=ss.headD [] ∧ dropFrame (encodeTuple ss)=encodeTuple ss.tail := by
    cases ss <;> simp [encodeTuple_cons,encodeTuple_nil,unframe,dropFrame]
  have append : encodeTuple (log++[q])=encodeTuple log++frame q := by
    simpa [encodeTuple_cons,encodeTuple_nil] using GGMHM.encodeTuple_append' log [q]
  have hhead : (ss.head?.getD []).length≤n := by simpa [he.1] using ha
  have htail : (encodeTuple ss.tail).length≤n := he.2 ▸ hrest
  have hctail : (flat cs.tail).length≤n := bankTail cs ▸ hdrop
  rw [machine,run_parseM _ (by unfold Reserved;decide) _ (flags ..).1 (flags ..).2 _ _ xs rfl
    (by intro a h;exact Nat.lt_succ_of_le (lim a h)) (Nat.le_succ_of_le fit)]
  simp only [code,run_seq,run_prim]
  rw [HashSignS.run_rdN_gen (o:=9) (x:=8) (d:=39) (by decide) (by decide) (by decide) _ _ rfl
    (by change (encodeTuple ss).length<n+1;omega)]
  rw [(render n l).run_code _ _ (by simp [xs,ws,ld,updApp,Prim.apply,Function.update_apply])]
  cases tick <;> cases fresh <;>
    simp (config:={decide:=true}) [render,value_tuple,blank,test,field,slice,cat,lit,framed,env,port,put,Prim.apply,ld,updApp,Function.update_apply,
      Yao.QueryBytes.enc_zero,hd, xs,ws,List.take_of_length_le ht,List.take_of_length_le hc,List.take_of_length_le hp,
      List.take_of_length_le hq,List.take_of_length_le hl,List.take_of_length_le hi,List.take_of_length_le hrest,List.take_of_length_le ha,
      List.take_of_length_le hdrop,List.take_of_length_le hhead,List.take_of_length_le htail,List.take_of_length_le hctail,he,append,bankHead,bankTail,List.replicate_succ]
theorem cost (n l : ℕ) : (machine n l).cost≤KM*(10000*(n+l+1))^2 := by
  apply (cost_parseM_le _ (flags ..).1 _ _).trans
  apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
  have count := (render n l).count 0
  have body : (render n l).bound≤1000*(n+l+1) := by
    simp [render,blank,test,field,slice,lit,cat,framed,tuple];omega
  simp only [code,pcount,pcount_rdN,List.length_cons,List.length_nil]
  simp only [pow_zero,Nat.reduceAdd] at count
  omega
end Foundations.FSGuestBankCursor
