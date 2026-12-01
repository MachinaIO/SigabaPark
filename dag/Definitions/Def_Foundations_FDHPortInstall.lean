import Definitions.Def_Foundations_FDHPortSpace
import Definitions.Def_Foundations_FDHRuntimeInverter

/-! # Installing the free-slot counter from a native TDF challenge -/
namespace Foundations.FDHPortInstall
open SigabaNeo Cslib ROM FDHRuntimeInit IDHostCircuit MerkleBounds
noncomputable def extend := (IDHostCircuit.root FDHRuntimeInit.input).cat rank.frame
noncomputable def machine (sp : Word) (j N B : ℕ) :=
  let I := FDHRuntimeInit.machine ⟨sp,j,B⟩
  I.andThenLin (extend.gate ⟨[],N,I.time⟩).M
theorem run (sp tp pk y : Word) (j N B : ℕ) (fit : (encodeTuple [tp,pk,y]).length≤B) :
    (machine sp j N B).run (encodeTuple [tp,pk,y]) =
    PMF.pure (FDHCacheController.record (encodeTuple [sp,pk]) y N (.waiting j,empty)) := by
  let a : FDHRuntimeInit.Args := ⟨sp,j,B⟩
  let I := FDHRuntimeInit.machine a
  let v := encodeTuple [encodeTuple [sp,pk],y,[],List.replicate j true,[]]
  have ini : I.run (encodeTuple [tp,pk,y])=PMF.pure v := FDHRuntimeInit.run a tp pk y fit
  have cap := ElGamalM.length_le_time_of_mem I (encodeTuple [tp,pk,y]) v (by rw [ini];simp)
  let b : FDHRuntimeInit.Args := ⟨[],N,I.time⟩
  let d : FDHRuntimeInit.input.D b := ⟨v,cap⟩
  change (I.andThenLin (extend.gate b).M).run _=_
  rw [Machine.run_andThenLin,ini,PMF.pure_bind]
  apply (extend.run b d).trans
  change PMF.pure (v ++ rank.frame.value b d)=_
  rw [frame_value]
  simp [v,FDHCacheController.record,FDHRuntimePhase.tagP,FDHRuntimePhase.dataP,ROMKDF.CacheEncoding.cache,
    ROMKDF.CacheEncoding.entries,Cascade.RedLookup.tableWord,FDHCacheCapacity.count,empty,unary,
    rank,constant,b,SigabaNeo.Tape.Prog.encodeTuple_cons,SigabaNeo.Tape.Prog.encodeTuple_nil,List.append_assoc]
end Foundations.FDHPortInstall

namespace Foundations.FDHPortInstall
open SigabaNeo Cslib ROM FDHRuntimeInit IDHostCircuit MerkleBounds
private theorem endCost : ∃ D k : ℕ,∀ N B,(extend.gate ⟨[],N,B⟩).M.cost≤D*(N+B+1)^k := by
  obtain ⟨D,k,l⟩ := extend.cost
  exact ⟨D,k,fun N B => (extend.gate ⟨[],N,B⟩).cost.trans (by simpa [FDHRuntimeInit.width] using l ⟨[],N,B⟩)⟩
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 6000 in
theorem uniform : ∃ K d : ℕ,∀ (sp : Word) j N B,(machine sp j N B).cost≤K*(sp.length+j+N+B+1)^d := by
  let W := fun x : Word × ℕ × ℕ × ℕ => x.1.length+x.2.1+x.2.2.1+x.2.2.2
  have w : Poly W (fun x => x.1.length+x.2.1+x.2.2.2) := linear (by intro x;dsimp [W];omega)
  have n : Poly W (fun x => x.2.2.1) := linear (by intro x;dsimp [W];omega)
  obtain ⟨C,e,h⟩ := FDHRuntimeInit.uniform
  let ini := fun x : Word × ℕ × ℕ × ℕ => FDHRuntimeInit.machine ⟨x.1,x.2.1,x.2.2.2⟩
  have c : Poly W (fun x => (ini x).cost)  := ((const C).mul ((w.add (const 1)).pow e)).of_le
    (fun x => h ⟨x.1,x.2.1,x.2.2.2⟩)
  have t := c.of_le (fun x => (ini x).time_le_cost)
  obtain ⟨D,k,l⟩ := endCost
  have tail := ((const D).mul (((n.add t).add (const 1)).pow k)).of_le
    (fun x => l x.2.2.1 (ini x).time)
  have all : Poly W (fun x => (machine x.1 x.2.1 x.2.2.1 x.2.2.2).cost) :=
    GenericThresholdSig.KeyGenTape.seqCost c tail
  obtain ⟨K,d,b⟩ := all
  exact ⟨K,d,fun sp j N B => b (sp,j,N,B)⟩
end Foundations.FDHPortInstall
