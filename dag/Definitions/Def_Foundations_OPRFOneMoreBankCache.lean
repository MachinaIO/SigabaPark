import Definitions.Def_Foundations_OPRFOneMoreBankScore
import Definitions.Def_Foundations_OPRFOneMoreDigestRelay

/-! # First-cache transaction with a physically prefetched one-more bank
For fixed-width group encodings a fresh input consumes exactly one framed
ticket. A repeated input preserves the complete bank and the next ordinal.
The output contains the ordinal and group together for either source port. -/
namespace Foundations.OPRFOneMoreBankCache
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP ROM
open Cascade.PacketChain Cascade.PacketRoute Yao.PrepWriter FSCacheTape Cascade.RedLookup

def prepW (B : ℕ) := let f:=field B; tuple [tuple [f 1,f 2],f 1,f 2,f 3,f 4]
noncomputable def prep (B : ℕ) := route B [1,2,3,4] (prepW B)
theorem prep_run (B : ℕ) (k t i bank : ROM.Word) (h : (encodeTuple [k,t,i,bank]).length≤B) :
    (prep B).M.run (encodeTuple [k,t,i,bank])=PMF.pure (encodeTuple [encodeTuple [k,t],k,t,i,bank]) := by
  rw [prep,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl h]
  have l (v) (hv : v∈[k,t,i,bank]) := (field_len _ _ hv).trans h
  simp (config:={decide:=true}) [prepW,value_tuple,field,slice,env,port,ld,updApp,Function.update_apply,
    List.take_of_length_le (l k (by simp)),List.take_of_length_le (l t (by simp)),
    List.take_of_length_le (l i (by simp)),List.take_of_length_le (l bank (by simp))]

def spreadW (B : ℕ) := let f:=field B; cat (f 1) (tuple [f 2,f 3,f 4,f 5])
noncomputable def spread (B : ℕ) := route B [1,2,3,4,5] (spreadW B)
theorem spread_run (B : ℕ) (flag k t i bank : ROM.Word) (h : (encodeTuple [flag,k,t,i,bank]).length≤B) :
    (spread B).M.run (encodeTuple [flag,k,t,i,bank])=PMF.pure (flag++encodeTuple [k,t,i,bank]) := by
  rw [spread,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl h]
  have l (v) (hv : v∈[flag,k,t,i,bank]) := (field_len _ _ hv).trans h
  simp (config:={decide:=true}) [spreadW,value_tuple,cat,field,slice,env,port,ld,updApp,Function.update_apply,
    List.take_of_length_le (l flag (by simp)),List.take_of_length_le (l k (by simp)),List.take_of_length_le (l t (by simp)),
    List.take_of_length_le (l i (by simp)),List.take_of_length_le (l bank (by simp))]

def pickW (B w : ℕ) := let f:=field B
  let cell := cat (framed (f 6)) (slice 7 0 (2*w+1))
  let row := tuple [f 4,lit [false],cell]
  blank 1 (tuple [cell,cat (framed row) (f 5),cat (lit [true]) (f 6),slice 7 (2*w+1) B])
    (tuple [f 3,f 5,f 6,f 7])
noncomputable def pick (B w : ℕ) := route B [1,2,3,4,5,6,7] (pickW B w)

def packet (hit : Option ROM.Word) (x t i g rest : ROM.Word) :=
  let cell := encodeTuple [i,g]
  match hit with
  | none => encodeTuple [cell,MultiTapeTM.frame (encodeTuple [x,[false],cell]) ++ t,true::i,rest]
  | some old => encodeTuple [old,t,i,MultiTapeTM.frame g ++ rest]

theorem pick_run (B : ℕ) (hit : Option ROM.Word) (x t i g rest : ROM.Word) :
    let flag := resultWord (hit.map (false,·))
    let bank := MultiTapeTM.frame g ++ rest
    (flag ++ encodeTuple [x,t,i,bank]).length≤B →
    (pick B g.length).M.run (flag ++ encodeTuple [x,t,i,bank])=PMF.pure (packet hit x t i g rest) := by
  intro flag bank h
  let f : ROM.Word := if hit.isSome then [true] else []
  let tag : ROM.Word := if hit.isSome then [false] else []
  let v := hit.getD []
  have e : flag ++ encodeTuple [x,t,i,bank] = encodeTuple [f,tag,v,x,t,i,bank] := by
    cases hit <;> simp [flag,resultWord,f,tag,v,encodeTuple_cons,encodeTuple_nil,List.append_assoc]
  rw [e] at h ⊢
  rw [pick,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl h]
  have l (a) (ha : a∈[f,tag,v,x,t,i,bank]) := (field_len _ _ ha).trans h
  have lx := l x (by simp);have lt := l t (by simp);have li := l i (by simp)
  have lv := l v (by simp);have lb := l bank (by simp)
  have lr : rest.length≤B := by dsimp [bank] at lb; simp only [List.length_append] at lb;omega
  have stride : 2*g.length+1 = (MultiTapeTM.frame g).length := by simp
  have take : bank.take (2*g.length+1)=MultiTapeTM.frame g := by rw [stride];simp [bank]
  have drop : bank.drop (2*g.length+1)=rest := by rw [stride];simp [bank]
  simp (config:={decide:=true}) only [pickW,blank,value_tuple,List.map_cons,List.map_nil,cat,lit,framed,field,slice,
    env,port,ld,updApp,Function.update_apply,List.drop_zero,take,drop,List.take_of_length_le lr,
    List.take_of_length_le lx,List.take_of_length_le lt,List.take_of_length_le li,List.take_of_length_le lv,List.take_of_length_le lb]
  cases hit <;> simp [f,v,bank] at lv lb <;> simp [f,v,packet,bank,encodeTuple_cons,encodeTuple_nil,List.take_of_length_le,lx,li,lt,lr,lv,lb]

noncomputable def stage (B m n w : ℕ) := carry (prep B) (fun _ => SigmaParallel.stage (OPRFOneMoreCacheTapes.probe m n))
  (fun b => chain (spread b) (fun c => pick c w))

theorem native (B m n : ℕ) (T : ROM.Table) (x i g rest : ROM.Word)
    (hm : T.length≤m) (hx : x.length≤n) (ht : (wire T).length≤n)
    (hi : (encodeTuple [x,wire T,i,MultiTapeTM.frame g ++ rest]).length≤B) :
    (stage B m n g.length).M.run (encodeTuple [x,wire T,i,MultiTapeTM.frame g ++ rest]) =
      PMF.pure (packet (T.lookup x) x (wire T) i g rest) := by
  apply pure_carry _ _ _ _ _ _ _ (prep_run _ _ _ _ _ hi)
  · intro _;exact OPRFOneMoreCacheTapes.probe_law _ _ _ _ hm hx ht
  intro room
  apply pure_chain _ _ _ _ (spread_run _ _ _ _ _ _ room)
  exact pick_run _ _ _ _ _ _ _

open OPRFOneMoreClient OPRFOneMoreTapeView OPRFOneMoreCacheTapes OPRFOneMoreFirstCache OPRFOneMoreBankExecution
variable {G Y : Type} [DecidableEq G]

/-- The cache bytes, next ordinal and remaining bank all advance in one transaction. -/
theorem transition (C : Codec G Y) (B m n w : ℕ) (width : ∀ v,(C.group v).length=w)
    (T : ROM.Table) (s : Cache ROM.Word G Y) (rep : Represents C.group T s) (x : ROM.Word) (g : G) (xs : List G)
    (hm : T.length≤m) (hx : x.length≤n) (ht : (wire T).length≤n)
    (hi : (encodeTuple [x,wire T,unary s.first.length,words C (g::xs)]).length≤B) :
    (stage B m n w).M.run (encodeTuple [x,wire T,unary s.first.length,words C (g::xs)]) = PMF.pure
      (match s.first.lookup x with
      | some old => encodeTuple [groupEntry C.group ((inputs s).idxOf x) old,wire T,unary s.first.length,words C (g::xs)]
      | none => let cell := groupEntry C.group s.first.length g
                encodeTuple [cell,wire ((x,cell)::T),unary (s.first.length+1),words C xs]) := by
  have step := native B m n T x (unary s.first.length) (C.group g) (words C xs) hm hx ht hi
  rw [width,rep x] at step
  cases hit : s.first.lookup x with
  | none => simpa [hit,packet,groupEntry,wire,FSCacheTape.tagged,GGM.encE,unary,words,encodeTuple_cons,List.replicate_succ] using step
  | some v => simpa [hit,packet,words,encodeTuple_cons] using step

end Foundations.OPRFOneMoreBankCache
