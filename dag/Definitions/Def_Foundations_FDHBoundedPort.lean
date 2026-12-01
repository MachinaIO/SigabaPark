import Definitions.Def_Foundations_FDHCompiledCacheCost

/-! # Bounded, compiled adaptive TDP handler on runtime challenge records -/
namespace Foundations.FDHBoundedPort
open SigabaNeo SigabaNeo.Tape.Prog Cslib ROM FDHDynamicSlot FDHRuntimePhase FDHRuntimePhaseLaw
open FDHCacheCapacity FDHRuntimeWires IDHostCircuit MerkleBounds
noncomputable def splitWire :=
  let s := field 1
  tupleW [tupleW [field 0,tupleW [s.atField 0,s.atField 1,s.atField 2,s.atField 3,s.atField 4]],s]
noncomputable def front (B : ℕ) := splitWire.gate B
noncomputable def core (a : FDHCompiledCache.Args) :=
  FDHCompiledCache.machine {a with B := (front a.B).bound}
noncomputable def paired (a : FDHCompiledCache.Args) := Carry.onFirst (core a) (front a.B).bound
noncomputable def machine (a : FDHCompiledCache.Args) :=
  ((front a.B).M.andThenLin (paired a)).andThenLin (FDHCacheController.machine (paired a).time)
theorem run (a : FDHCompiledCache.Args) (q : Fin 2 × Word) (s : Store) (pk y : Word) (f : Word → Word)
    (ok : Valid a.h a.N s) (op : a.pub=FDHROM.isPublic q)
    (eval : ∀ x,x.length=a.h.outLen →
      (a.M.run (encodeTuple [TDF.paramsWord a.tp,pk,x])).map StreamCipher.dec1=PMF.pure (f x))
    (fit : (encodeTuple [q.2,FDHCacheController.record (encodeTuple [Signature.paramsWord a.p,pk]) y a.N s]).length≤a.B) :
    let src := encodeTuple [Signature.paramsWord a.p,pk]
    let store := FDHCacheController.record src y a.N s
    (machine a).run (encodeTuple [q.2,store])=
      (capped a.h (FDHNativeSigningJournal.allowed a.p) f y a.N q s).map
        (fun r => encodeTuple [r.1,FDHCacheController.record src y a.N r.2]) := by
  intro src store
  let es := FDHRuntimeLookup.store src y (tagP s.1) (dataP s.1) (ROMKDF.CacheEncoding.cache s.2)
  let req := encodeTuple [q.2,es]
  let d : FDHRuntimeWires.input.D a.B := ⟨_,fit⟩
  have fe : splitWire.value a.B d=encodeTuple [req,store] := by
    simp [splitWire,tuple_value,value_at,field,raw,IDHostCircuit.root,FDHRuntimeWires.input,d,
      req,store,es,FDHRuntimeLookup.store,FDHCacheController.record,nth_tuple,List.getD,src]
  have len := splitWire.fits a.B d
  rw [fe] at len
  have smaller := (Cascade.PacketRoute.field_len [req,store] req (List.mem_cons_self ..)).trans len
  let μ := FDHDynamicSlot.host a.h (FDHNativeSigningJournal.allowed a.p) f y q s
  have rawCore : (core a).run req=μ.map observe := FDHCompiledCache.run _ q s pk y f ok op eval smaller
  let full := fun r => encodeTuple [observe r,store]
  have mid : (paired a).run (encodeTuple [req,store])=μ.map full := by
    rw [paired,encodeTuple_cons,Carry.run_onFirst _ _ req (encodeTuple [store]) (by simpa only [front,encodeTuple_cons] using len),
      rawCore,PMF.map_comp];rfl
  have hd : (front a.B).M.run (encodeTuple [q.2,store])=PMF.pure (encodeTuple [req,store]) :=
    (splitWire.run a.B d).trans (congrArg PMF.pure fe)
  rw [machine,Machine.run_andThenLin,Machine.run_andThenLin,hd,PMF.pure_bind,mid,PMF.bind_map]
  apply FDHCacheController.joint
  intro r hr
  apply ElGamalM.length_le_time_of_mem (paired a) (encodeTuple [req,store])
  rw [mid];exact (PMF.mem_support_map_iff ..).mpr ⟨r,hr,rfl⟩
end Foundations.FDHBoundedPort

namespace Foundations.FDHBoundedPort
open SigabaNeo MerkleBounds FDHCompiledCache
theorem uniform : ∃ K d : ℕ,∀ a,(FDHBoundedPort.machine a).cost≤K*(FDHCompiledCache.width a+1)^d := by
  change Cost _
  have B : Cost FDHCompiledCache.Args.B := linear (by intro a;dsimp [width];omega)
  obtain ⟨C,e,h⟩ := splitWire.cost
  have g := ((const C).mul ((B.add (const 1)).pow e)).of_le (fun a => h a.B)
  have orig : Cost width := linear (by intro a;omega)
  have w : Cost (fun a => width {a with B := (front a.B).bound}) := (g.add orig).of_le (by
    intro a;dsimp [width,front];omega)
  obtain ⟨D,k,l⟩ := FDHCompiledCache.uniform
  have sub := ((const D).mul ((w.add (const 1)).pow k)).of_le (fun a => l {a with B := (front a.B).bound})
  have pair : Cost (fun a => (paired a).cost) :=
    (((const 4).mul g).add (const 15921400)).mul sub |>.of_le (fun a => Carry.cost_onFirst_le ..)
  obtain ⟨F,t,z⟩ := FDHCacheController.uniform
  have fin := ((const F).mul (((pair.of_le (fun a => (paired a).time_le_cost)).add (const 1)).pow t)).of_le
    (fun a => z (paired a).time)
  exact GenericThresholdSig.KeyGenTape.seqCost (GenericThresholdSig.KeyGenTape.seqCost (g.of_le (fun a => (front a.B).cost)) pair) fin
end Foundations.FDHBoundedPort
