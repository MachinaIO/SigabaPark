import Definitions.Def_Foundations_FDHCacheCapacity
import Definitions.Def_Foundations_FDHRuntimeInit

/-! # Native capacity control for the FDH inversion cache
The private store keeps a unary count of its free entries. The controller
consumes one cell exactly when the phase handler inserts a root. At zero
capacity it returns the empty reply and retains the complete saved record. -/
namespace Foundations.FDHCacheController
open SigabaNeo.Tape.Prog GGMHM SigabaNeo Cslib ROM FDHDynamicSlot FDHRuntimePhase FDHRuntimePhaseLaw
open ROMKDF.CacheEncoding FDHCacheCapacity IDHostCircuit FDHRuntimeWires
def record (src y : Word) (N : ℕ) (s : Store) := encodeTuple
  [src,y,tagP s.1,dataP s.1,cache s.2,unary (N-count s)]
noncomputable def wire :=
  let next := field 0
  let old := field 1
  let fuel := old.atField 5
  let left := IDMarkedDispatch.choose (next.atField 3) (old.atField 4) fuel (tailW fuel)
  let live := tupleW [next.atField 0,tupleW [old.atField 0,old.atField 1,
    next.atField 1,next.atField 2,next.atField 3,left]]
  let nil := literal FDHRuntimeWires.input []
  IDMarkedDispatch.choose fuel nil (tupleW [nil,old]) live
noncomputable def machine (B : ℕ) := (wire.gate B).M
def transition (src y : Word) (N : ℕ) (s : Store) (r : Word × Store) :=
  if count s<N then encodeTuple [r.1,record src y N r.2] else encodeTuple [[],record src y N s]

private theorem capLaw (N : ℕ) (h : ROM.Params) (s t : Store) (q : Word)
    (active : count s<N) (step : Extends h q s.2 t.2) :
    (if cache t.2=cache s.2 then unary (N-count s) else (unary (N-count s)).tail)=unary (N-count t) := by
  rcases step with eq | ⟨v,_,_,eq⟩
  · simp [cache,entries,count,eq]
  · have ne : cache t.2≠cache s.2 := by
      intro same
      have sz := congrArg List.length same
      simp [cache,entries,eq,Cascade.RedLookup.tableWord,encodeTuple_cons,Turing.MultiTapeTM.length_frame] at sz
    rw [if_neg ne]
    simp [count,unary,List.tail_replicate,eq,Nat.sub_sub]

theorem run (B N : ℕ) (h : ROM.Params) (allow : Word → Bool) (f : Word → Word)
    (src y : Word) (q : Fin 2 × Word) (s : Store) (r : Word × Store)
    (hr : r∈(FDHDynamicSlot.host h allow f y q s).support)
    (fit : (encodeTuple [observe r,record src y N s]).length≤B) :
    (machine B).run (encodeTuple [observe r,record src y N s])=PMF.pure (transition src y N s r) := by
  let d : FDHRuntimeWires.input.D B := ⟨_,fit⟩
  apply (wire.run B d).trans
  have sel (a b t e : Wire FDHRuntimeWires.input) :
      (IDMarkedDispatch.choose a b t e).value B d=(if a.value B d=b.value B d then t.value B d else e.value B d) := rfl
  have tail (u : Wire FDHRuntimeWires.input) : (tailW u).value B d=(u.value B d).tail := rfl
  change PMF.pure (wire.value B d)=_
  simp only [wire,sel,tuple_value,List.map_cons,List.map_nil,tail]
  simp only [field,value_at]
  simp only [raw,root,FDHRuntimeWires.input,d,observe,pkt,record,nth_tuple,List.getD,
    List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,literal]
  by_cases active : count s<N
  · have pos : 0<N-count s := by omega
    have nonempty : unary (N-count s)≠[] := by simp [unary];omega
    simp [transition,active,nonempty,record,capLaw N h s r.2 q.2 active (FDHCacheCapacity.step h allow f y q s r hr)]
  · have zero : N-count s=0 := by omega
    simp [transition,active,zero,unary,record]

theorem joint (B N : ℕ) (h : ROM.Params) (allow : Word → Bool) (f : Word → Word)
    (src y : Word) (q : Fin 2 × Word) (s : Store)
    (fit : ∀ r∈(FDHDynamicSlot.host h allow f y q s).support,(encodeTuple [observe r,record src y N s]).length≤B) :
    ((FDHDynamicSlot.host h allow f y q s).bind fun r =>
      (machine B).run (encodeTuple [observe r,record src y N s])) =
      (capped h allow f y N q s).map (fun r => encodeTuple [r.1,record src y N r.2]) := by
  calc
    _ = (FDHDynamicSlot.host h allow f y q s).map (transition src y N s) := by
      rw [←PMF.bind_pure_comp]
      apply Probability.PMF.bind_congr_on_support
      intro r hr
      exact run B N h allow f src y q s r hr (fit r hr)
    _ = _ := by
      change (FDHDynamicSlot.host h allow f y q s).map (fun r => transition src y N s r)=_
      by_cases active : count s<N
      · simp [capped,transition,active]
      · simp [capped,transition,active];exact PMF.map_const ..
theorem uniform : ∃ K d : ℕ,∀ B,(machine B).cost≤K*(B+1)^d := by
  obtain ⟨K,d,b⟩ := wire.cost
  exact ⟨K,d,fun B => (wire.gate B).cost.trans (b B)⟩
end Foundations.FDHCacheController
