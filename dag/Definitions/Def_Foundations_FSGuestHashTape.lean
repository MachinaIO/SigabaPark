import Definitions.Def_Foundations_FSGuestSigningTape
import Definitions.Def_Foundations_BLSCacheMachine

/-! # Native indexed cache for the fixed-coin ROM signature guest
The same serialized cache serves signing, ordinary hashing and terminal index
lookup. A fresh in-domain call installs the head challenge at the next index.
A repeated call returns the previously stored challenge and original index,
including a signing-programmed entry whose challenge has no public index. -/
namespace Foundations.FSGuestHashTape
open SigabaNeo Cslib ROM SigmaProtocol FSSignatureReplay FSReplayPass FSGuestSigningTape
open GGM GGMHM Cascade.RedLookup
local instance : BEq Word := instBEqOfDecidableEq
abbrev Value (p : SigmaProtocol.Params) := Challenge p × Option ℕ
def payload {p : SigmaProtocol.Params} (v : Value p) :=
  (v.2.isSome,encodeTuple [List.ofFn v.1,List.replicate (v.2.getD 0) true])
def rows {p : SigmaProtocol.Params} (s : Cache p) := s.table.map (row (p:=p))
theorem lookup {p : SigmaProtocol.Params} (T : List (Word × Value p)) (q : Word) :
    lookV (T.map (row (p:=p))) q=(T.lookup q).map (payload (p:=p)) := by
  induction T with
  | nil => rfl
  | cons e T ih =>
    obtain ⟨w,c,i⟩ := e
    by_cases eq : w=q
    · subst w;simp [row,payload,lookV,List.lookup]
    · have no : (q==w)=false := beq_eq_false_iff_ne.mpr (Ne.symm eq)
      simpa [row,lookV,List.find?_cons,List.lookup,eq,no] using ih
theorem wire {p : SigmaProtocol.Params} (s : Cache p) : tableWord (rows s)=FSGuestSigningTape.table s := by
  simp only [tableWord,rows,List.map_map,FSGuestSigningTape.table,FSGuestSigningTape.entry,Function.comp_def] <;> rfl
theorem probe {p : SigmaProtocol.Params} (s : Cache p) (q : Word) (m n : ℕ) (len : s.table.length≤m)
    (fit : (encodeTuple [q,FSGuestSigningTape.table s]).length≤n) :
    (lookupM (n+1) m n).run (encodeTuple [q,FSGuestSigningTape.table s])=
      PMF.pure (resultWord ((s.table.lookup q).map (payload (p:=p)))) := by
  rw [←wire] at fit ⊢
  rw [run_lookupM _ _ _ _ _ (by simpa [rows] using len) _ fit,rows,lookup]
  intro e he
  have h := Cascade.PacketRoute.field_len ((rows s).map encE) _ (List.mem_map_of_mem (f:=encE) he)
  have l := Cascade.PacketRoute.field_len [q,tableWord (rows s)] _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))
  change (encE e).length<n+1
  exact Nat.lt_succ_of_le (h.trans (l.trans fit))

theorem install {p : SigmaProtocol.Params} (ps : Signature.Params) (cap : ℕ) (d : Challenge p)
    (s : Cache p) (cs : List (Challenge p)) (ls : List Word) (q : Word) (ok : q.length≤cap) (m E : ℕ)
    (len : s.table.length≤m) (entries : ∀ e∈rows s,EntOK E e)
    (fits : EntOK E (q,payload (p:=p) (cs.headD d,some s.count))) :
    let fallback := payload (p:=p) (cs.headD d,some s.count)
    let r := FSGuestTransition.step p ps cap d (1,q) (s,cs,ls)
    let index := ((s.table.lookup q).getD (cs.headD d,some s.count)).2
    (BLSCacheMachine.machine E m (BLSCacheMachine.room E m)).run (BLSCacheMachine.input q (rows s) fallback)=
      PMF.pure (encodeTuple [[index.isSome],encodeTuple [r.1,List.replicate (index.getD 0) true],FSGuestSigningTape.table r.2.1]) := by
  intro fallback r index
  rw [BLSCacheMachine.law _ _ _ _ _ (by simpa [rows] using len) entries fits]
  unfold BLSCacheMachine.step rows
  rw [lookup]
  cases eq : s.table.lookup q with
  | none =>
    simp [eq,r,index,fallback,FSGuestTransition.step,ok,payload,BLSCacheMachine.output,FSGuestSigningTape.table,tableWord,row,FSGuestSigningTape.entry,List.map_map,Function.comp_def] <;> rfl
  | some a =>
    simp [eq,r,index,fallback,FSGuestTransition.step,ok,payload,BLSCacheMachine.output,FSGuestSigningTape.table,tableWord,row,FSGuestSigningTape.entry,List.map_map,Function.comp_def] <;> rfl
end Foundations.FSGuestHashTape
