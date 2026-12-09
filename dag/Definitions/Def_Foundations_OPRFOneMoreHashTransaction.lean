import Definitions.Def_Foundations_OPRFOneMoreBankCache

/-! # One physical second-hash request, including first-use challenge allocation
The tape retains the first table, current ordinal and unspent tickets while
updating the digest table and candidate journal. A receiver may make its
second-hash request before asking the corresponding first-hash question. -/
namespace Foundations.OPRFOneMoreHashTransaction
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP ROM
open Cascade.PacketChain Cascade.PacketRoute Yao.PrepWriter FSCacheTape
open OPRFOneMoreClient OPRFOneMoreTapeView OPRFOneMoreCacheTapes OPRFOneMoreFirstCache OPRFOneMoreBankExecution OPRFOneMoreOutputTape
variable {G : Type} [DecidableEq G]

def openEntryW (B : ℕ) := let f:=field B; cat (f 1) (tuple [f 2,f 3,f 4,f 5,f 6,f 7,f 8])
noncomputable def openEntry (B : ℕ) := route B [1,2,3,4,5,6,7,8] (openEntryW B)
theorem openEntry_run (B : ℕ) (cell t i bank x g t2 log : ROM.Word) (h : (encodeTuple [cell,t,i,bank,x,g,t2,log]).length≤B) :
    (openEntry B).M.run (encodeTuple [cell,t,i,bank,x,g,t2,log])=PMF.pure (cell ++ encodeTuple [t,i,bank,x,g,t2,log]) := by
  rw [openEntry,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl h]
  have l (a) (ha : a∈[cell,t,i,bank,x,g,t2,log]) := (field_len _ _ ha).trans h
  simp (config:={decide:=true}) [openEntryW,value_tuple,cat,field,slice,env,Yao.PrepWriter.port,ld,updApp,Function.update_apply,
    List.take_of_length_le (l cell (by simp)),List.take_of_length_le (l t (by simp)),List.take_of_length_le (l i (by simp)),List.take_of_length_le (l bank (by simp)),List.take_of_length_le (l x (by simp)),List.take_of_length_le (l g (by simp)),List.take_of_length_le (l t2 (by simp)),List.take_of_length_le (l log (by simp))]

def digestArgsW (B : ℕ) := let f:=field B; tuple [tuple [tuple [f 6,f 7],f 8,f 1,f 7,f 9],f 3,f 4,f 5]
noncomputable def digestArgs (B : ℕ) := route B [1,2,3,4,5,6,7,8,9] (digestArgsW B)
theorem digestArgs_run (B : ℕ) (idx v t i bank x g t2 log : ROM.Word) (h : (encodeTuple [idx,v,t,i,bank,x,g,t2,log]).length≤B) :
    (digestArgs B).M.run (encodeTuple [idx,v,t,i,bank,x,g,t2,log])=PMF.pure (encodeTuple [encodeTuple [encodeTuple [x,g],t2,idx,g,log],t,i,bank]) := by
  rw [digestArgs,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl h]
  have l (a) (ha : a∈[idx,v,t,i,bank,x,g,t2,log]) := (field_len _ _ ha).trans h
  simp (config:={decide:=true}) [digestArgsW,value_tuple,cat,field,slice,env,Yao.PrepWriter.port,ld,updApp,Function.update_apply,
    List.take_of_length_le (l idx (by simp)),List.take_of_length_le (l v (by simp)),List.take_of_length_le (l t (by simp)),List.take_of_length_le (l i (by simp)),List.take_of_length_le (l bank (by simp)),List.take_of_length_le (l x (by simp)),List.take_of_length_le (l g (by simp)),List.take_of_length_le (l t2 (by simp)),List.take_of_length_le (l log (by simp))]

noncomputable def after (B m n ell : ℕ) :=
  chain (OPRFOneMoreBankCache.spread B) (fun b => chain (openEntry b) (fun c =>
    chain (digestArgs c) (fun d => ShamirRoot.first d (OPRFOneMoreDigestRelay.stage d m n ell))))

theorem after_run (C : Codec G ROM.Word) (B m n ell : ℕ) (s : Cache ROM.Word G ROM.Word)
    (x : ROM.Word) (g : G) (v t i bank : ROM.Word) (hm : s.second.length≤m) (hl : ell≤n)
    (hx : (secondKey C.group x g).length≤n) (ht : (wire (secondTable C.group s)).length≤n)
    (hi : (encodeTuple [encodeTuple [encodeTuple [unary (assign s (x,g)).1,v],t,i,bank],
      x,C.group g,wire (secondTable C.group s),output C s]).length≤B) :
    (after B m n ell).M.run (encodeTuple [encodeTuple [encodeTuple [unary (assign s (x,g)).1,v],t,i,bank],
      x,C.group g,wire (secondTable C.group s),output C s]) =
      (secondLaw (uniformWord ell) s x g).map (fun r => encodeTuple
        [encodeTuple [encodeTuple [r.1,wire (secondTable C.group r.2)],output C r.2],t,i,bank]) := by
  let idx := unary (assign s (x,g)).1
  let tw := wire (secondTable C.group s)
  let log := output C s
  apply pure_chain _ _ _ _ (OPRFOneMoreBankCache.spread_run _ _ _ _ _ _ hi)
  intro fit
  have e₁ : encodeTuple [encodeTuple [idx,v],t,i,bank] ++ encodeTuple [x,C.group g,tw,log] =
      encodeTuple [encodeTuple [idx,v],t,i,bank,x,C.group g,tw,log] := by simp [encodeTuple_cons,encodeTuple_nil,List.append_assoc]
  rw [e₁] at fit ⊢
  apply pure_chain _ _ _ _ (openEntry_run _ _ _ _ _ _ _ _ _ fit)
  intro cap
  have e₂ : encodeTuple [idx,v] ++ encodeTuple [t,i,bank,x,C.group g,tw,log] = encodeTuple [idx,v,t,i,bank,x,C.group g,tw,log] := by
    simp [encodeTuple_cons,encodeTuple_nil,List.append_assoc]
  rw [e₂] at cap ⊢
  apply pure_chain _ _ _ _ (digestArgs_run _ _ _ _ _ _ _ _ _ _ cap)
  intro room
  rw [first_run _ _ _ _ room]
  erw [OPRFOneMoreDigestRelay.native C _ m n ell s x g hm hl hx ht ((field_len _ _ (List.Mem.head _)).trans room),PMF.map_comp]
  rfl

noncomputable def stage (B m n w ell : ℕ) :=
  chain (ShamirRoot.first B (OPRFOneMoreBankCache.stage B m n w)) (fun b => after b m n ell)

structure Next (G : Type) where
  cache : Cache ROM.Word G ROM.Word
  group : G
  table : ROM.Table
  bank : List G

def next (C : Codec G ROM.Word) (s : Cache ROM.Word G ROM.Word) (T : ROM.Table) (x : ROM.Word) (g : G) (xs : List G) : Next G :=
  match s.first.lookup x with
  | none => ⟨putFirst s x g,g,(x,groupEntry C.group s.first.length g)::T,xs⟩
  | some v => ⟨s,v,T,g::xs⟩

theorem stable (C : Codec G ROM.Word) (s : Cache ROM.Word G ROM.Word) (T : ROM.Table) (x : ROM.Word) (g : G) (xs : List G)
    (cover : Covered s) :
    (next C s T x g xs).cache.second=s.second ∧ output C (next C s T x g xs).cache=output C s := by
  cases h : s.first.lookup x with
  | none => exact ⟨by simp [next,h,putFirst],by simpa [next,h] using old_rows C s cover x g⟩
  | some v => simp [next,h]

theorem first (C : Codec G ROM.Word) (B m n w : ℕ) (width : ∀ v,(C.group v).length=w)
    (T : ROM.Table) (s : Cache ROM.Word G ROM.Word) (rep : Represents C.group T s) (x : ROM.Word) (g : G) (xs : List G)
    (hm : T.length≤m) (hx : x.length≤n) (ht : (wire T).length≤n)
    (hi : (encodeTuple [x,wire T,unary s.first.length,words C (g::xs)]).length≤B) :
    let r := next C s T x g xs
    (OPRFOneMoreBankCache.stage B m n w).M.run (encodeTuple [x,wire T,unary s.first.length,words C (g::xs)]) = PMF.pure
      (encodeTuple [groupEntry C.group ((inputs r.cache).idxOf x) r.group,wire r.table,unary r.cache.first.length,words C r.bank]) := by
  intro r
  rw [OPRFOneMoreBankCache.transition C B m n w width T s rep x g xs hm hx ht hi]
  cases h : s.first.lookup x with
  | some v => simp [r,next,h]
  | none =>
    have miss : x∉inputs s := by
      intro mem
      obtain ⟨⟨a,b⟩,hab,e⟩ := List.mem_map.mp mem
      dsimp at e;subst a
      simpa using List.lookup_eq_none_iff.mp h (x,b) hab
    simp [r,next,h,putFirst,inputs,List.idxOf_append_of_notMem (show x ∉ s.first.map Prod.fst from miss)]

private theorem ordinal (s : Cache ROM.Word G ROM.Word) (x : ROM.Word) (v : G) :
    (assign s (x,v)).1=(inputs s).idxOf x := by
  unfold assign
  generalize inputs s = ls
  induction ls with
  | nil => rfl
  | cons y ys ih => simp only [List.idxOf_cons,cond_eq_ite,beq_iff_eq] at *;rw [ih]

set_option maxHeartbeats 250000 in
theorem native (C : Codec G ROM.Word) (B m n w ell : ℕ) (width : ∀ v,(C.group v).length=w)
    (T : ROM.Table) (s : Cache ROM.Word G ROM.Word) (rep : Represents C.group T s) (cover : Covered s)
    (x : ROM.Word) (g v : G) (xs : List G) (hm : T.length≤m) (hx : x.length≤n) (ht : (wire T).length≤n)
    (hd : s.second.length≤m) (hl : ell≤n) (hk : (secondKey C.group x v).length≤n) (ht2 : (wire (secondTable C.group s)).length≤n)
    (hi : (encodeTuple [encodeTuple [x,wire T,unary s.first.length,words C (g::xs)],
      x,C.group v,wire (secondTable C.group s),output C s]).length≤B) :
    let r := next C s T x g xs
    (stage B m n w ell).M.run (encodeTuple [encodeTuple [x,wire T,unary s.first.length,words C (g::xs)],
      x,C.group v,wire (secondTable C.group s),output C s]) =
      (secondLaw (uniformWord ell) r.cache x v).map (fun z => encodeTuple
        [encodeTuple [encodeTuple [z.1,wire (secondTable C.group z.2)],output C z.2],wire r.table,unary r.cache.first.length,words C r.bank]) := by
  intro r
  let bankArg := encodeTuple [x,wire T,unary s.first.length,words C (g::xs)]
  let tail := [x,C.group v,wire (secondTable C.group s),output C s]
  let cell := groupEntry C.group ((inputs r.cache).idxOf x) r.group
  let resp := encodeTuple [cell,wire r.table,unary r.cache.first.length,words C r.bank]
  let a := OPRFOneMoreBankCache.stage B m n w
  have ha : a.M.run bankArg = PMF.pure resp :=
    OPRFOneMoreHashTransaction.first C B m n w width T s rep x g xs hm hx ht ((field_len (bankArg::tail) bankArg (List.Mem.head _)).trans hi)
  have hr : (ShamirRoot.first B a).M.run (encodeTuple (bankArg::tail)) = PMF.pure (encodeTuple (resp::tail)) := by
    rw [first_run B a bankArg tail hi,ha,PMF.pure_map]
  refine pure_chain (ShamirRoot.first B a) (fun b => after b m n ell) _ _ hr ?_
  intro fit
  obtain ⟨hsec,hout⟩ := stable C s T x g xs cover
  change r.cache.second=s.second at hsec
  change output C r.cache = output C s at hout
  have tw : secondTable C.group r.cache = secondTable C.group s := by simp [secondTable,hsec]
  let args := encodeTuple [resp,x,C.group v,wire (secondTable C.group r.cache),output C r.cache]
  have eq : args = encodeTuple (resp::tail) := by simp only [args,tail,tw,hout]
  rw [←eq] at fit ⊢
  have eqArgs : encodeTuple [encodeTuple [encodeTuple [unary (assign r.cache (x,v)).1,C.group r.group],wire r.table,unary r.cache.first.length,words C r.bank],x,C.group v,wire (secondTable C.group r.cache),output C r.cache]=args := by rw [ordinal];rfl
  have done := after_run C _ m n ell r.cache x v (C.group r.group) (wire r.table) (unary r.cache.first.length) (words C r.bank)
    (by rw [hsec];exact hd) hl hk (by rw [tw];exact ht2) (eqArgs.symm ▸ fit)
  rw [eqArgs] at done
  exact done

end Foundations.OPRFOneMoreHashTransaction
