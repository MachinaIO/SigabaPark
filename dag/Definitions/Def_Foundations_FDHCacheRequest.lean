import Definitions.Def_Foundations_FDHCacheEvaluation
import Definitions.Def_Foundations_BonehBoyenDomainPorts

/-! # Compiling an FDH phase request from the native RSA-independent TDP result
The two ports apply their respective message-length gates. A fresh admitted
coordinate prepends its stored preimage, and a repeated query reuses the
old cache. The pivot flag requires a fresh admitted public query. -/
namespace Foundations.FDHCacheRequest
open SigabaNeo Cslib ROM IDHostCircuit MerkleBounds FDHRuntimePhase
open GGM GGMHM FDHDynamicSlot FDHAdaptiveSlot FDHAdaptiveCacheView FDHAdaptiveGuess
open ROMKDF.CacheEncoding FDHCacheEvaluation FDHRuntimePhaseLaw FDHROM
structure Args where
  lens : Finset ℕ
  pub : Bool
  B : ℕ
def width (a : Args) := a.B+(BonehBoyen.DomainPorts.list a.lens).sum+(BonehBoyen.DomainPorts.list a.lens).length
def input : Input Args width where
  D := fun a => {w : Word // w.length≤a.B}
  word := fun _ x => x.val
  cap := Args.B
  fits := fun _ x => x.property
  poly := linear (by intro a;dsimp [width];omega)
noncomputable def admit (u : Wire input) : Wire input :=
  u.feed (fun a => ⟨BonehBoyen.DomainPorts.test a.lens,_,BonehBoyen.DomainPorts.cost _⟩)
    (fun a d => bit (decide (HasLen a.lens (u.value a d))))
    (by intro a d;exact BonehBoyen.DomainPorts.law ..) (by
      have sum : Poly width (fun a => (BonehBoyen.DomainPorts.list a.lens).sum) := linear (by intro a;dsimp [width];omega)
      have len : Poly width (fun a => (BonehBoyen.DomainPorts.list a.lens).length) := linear (by intro a;dsimp [width];omega)
      repeat' first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.add | with_reducible apply Poly.mul | with_reducible apply Poly.pow)
noncomputable def pub : Wire input where
  value := fun a _ => bit a.pub
  gate := fun a => (literal input (bit a.pub)).gate a
  run := fun a x => (literal input (bit a.pub)).run a x
  cost := by
    have b := input.poly
    change Poly width (fun a => KM*(a.B+SigabaNeo.Tape.Prog.pcount (SigabaNeo.Tape.Prog.putW (41 : Fin 42) (bit a.pub))+1)^2)
    apply ((MerkleBounds.const KM).mul (((b.add (MerkleBounds.const 3)).add (MerkleBounds.const 1)).pow 2)).of_le
    intro a
    apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
    cases eq : a.pub <;> simp [bit,input,SigabaNeo.Tape.Prog.pcount_putW]
noncomputable def wire :=
  let raw := IDHostCircuit.root input
  let image := raw.atField 0
  let x := (raw.atField 1).atField 0
  let row := (raw.atField 1).atField 1
  let hit := (row.atField 0).atField 0
  let q := (row.atField 1).atField 0
  let s := (row.atField 1).atField 1
  let old := s.atField 4
  let nil := literal input []
  let yes := literal input [true]
  let fresh := (tupleW [q,literal input [false],x]).frame.cat old
  let take := IDMarkedDispatch.choose (admit q) yes
  let resp := take (IDMarkedDispatch.choose pub yes image x) nil
  let updated := take (IDMarkedDispatch.choose hit yes old fresh) old
  let use := take (IDMarkedDispatch.choose hit yes nil pub) nil
  tupleW [s.atField 2,s.atField 3,q,s.atField 1,resp,old,updated,pub,use]

noncomputable def machine (a : Args) := (wire.gate a).M
def packet (f : Word → Word) (src y : Word) (q : Word) (s : Store) (v : Word) :=
  let x := rootFor q s v
  encodeTuple [f x,encodeTuple [x,row q src y s v]]
theorem run (a : Args) (h : ROM.Params) (allow : Word → Bool) (f : Word → Word)
    (src y : Word) (q : Fin 2 × Word) (s : Store) (v : Word)
    (op : a.pub=isPublic q)
    (domain : HasLen a.lens q.2 ↔ q.2.length≤h.maxInput ∧ (isPublic q=true ∨ allow q.2=true))
    (fit : (packet f src y q.2 s v).length≤a.B) :
    (machine a).run (packet f src y q.2 s v)=PMF.pure (request h allow f y q s v) := by
  let d : input.D a := ⟨_,fit⟩
  apply (wire.run a d).trans
  change PMF.pure (wire.value a d)=_
  have sel (u v y n : Wire input) : (IDMarkedDispatch.choose u v y n).value a d=
      (if u.value a d=v.value a d then y.value a d else n.value a d) := rfl
  have dom (u : Wire input) : (admit u).value a d=bit (decide (HasLen a.lens (u.value a d))) := rfl
  have cat (u v : Wire input) : (u.cat v).value a d=u.value a d++v.value a d := rfl
  simp only [wire,tuple_value,List.map_cons,List.map_nil,sel,cat,frame_value,dom,value_at]
  simp only [IDHostCircuit.root,input,d,packet,row,FDHRuntimeLookup.store,nth_tuple,
    List.getD,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,pub,literal]
  have flag : q.1=1 ↔ isPublic q=true := by simp [isPublic]
  cases hp : isPublic q <;> cases ha : allow q.2 <;> by_cases valid : q.2.length≤h.maxInput <;>
    cases hit : s.2.table.lookup q.2 <;>
    simp [rootFor,request,source,draw,supply,Cascade.RedLookup.resultWord,hit,nth_tuple,List.getD,domain,valid,
      hp,ha,op,bit,usable,flag,cache,entries,program,ROM.record,Cascade.RedLookup.tableWord,GGM.encE,
      SigabaNeo.Tape.Prog.encodeTuple_cons] <;> rfl
theorem uniform : ∃ K d : ℕ,∀ a,(machine a).cost≤K*(width a+1)^d := by
  obtain ⟨K,d,b⟩ := wire.cost
  exact ⟨K,d,fun a => (wire.gate a).cost.trans (b a)⟩
end Foundations.FDHCacheRequest
