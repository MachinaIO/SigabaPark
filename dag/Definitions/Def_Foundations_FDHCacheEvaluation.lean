import Definitions.Def_Foundations_FDHCacheController
import Definitions.Def_Foundations_FDHRuntimeImage

/-! # Feeding native TDF evaluation from the adaptive root cache
A cache hit supplies its stored root, including an empty root. A miss uses
the freshly sampled word. The public key is decoded from the retained client
input, and the lookup result travels with the evaluator's output. -/
namespace Foundations.FDHCacheEvaluation
open SigabaNeo Cslib ROM IDHostCircuit MerkleBounds FDHDynamicSlot FDHRuntimePhase
open ROMKDF.CacheEncoding Cascade.RedLookup
noncomputable def route :=
  let raw := IDHostCircuit.root FDHRuntimeInit.input
  let hit := raw.atField 0
  let row := raw.atField 1
  let store := row.atField 1
  let chosen := IDMarkedDispatch.choose (hit.atField 0) (literal _ [true]) (hit.atField 2) (row.atField 2)
  tupleW [tupleW [FDHRuntimeInit.paramsWire,(store.atField 0).atField 1],chosen,tupleW [chosen,raw]]
def row (q src y : Word) (s : Store) (v : Word) :=
  encodeTuple [resultWord ((s.2.table.lookup q).map (fun z => (false,z))),
    encodeTuple [q,FDHRuntimeLookup.store src y (tagP s.1) (dataP s.1) (cache s.2),v]]
def rootFor (q : Word) (s : Store) (v : Word) := (s.2.table.lookup q).getD v
noncomputable def machine (tp : Word) (B : ℕ) (M : Machine) :=
  let g := route.gate ⟨tp,0,B⟩
  g.M.andThenLin (FDHRuntimeImage.machine g.bound M)

theorem run (tp sp pk y : Word) (B : ℕ) (M : Machine) (q : Word) (s : Store) (v : Word)
    (fit : (row q (encodeTuple [sp,pk]) y s v).length≤B) :
    let r := row q (encodeTuple [sp,pk]) y s v
    let x := rootFor q s v
    (machine tp B M).run r=(M.run (encodeTuple [tp,pk,x])).map (fun w =>
      encodeTuple [StreamCipher.dec1 w,encodeTuple [x,r]]) := by
  intro r x
  let a : FDHRuntimeInit.Args := ⟨tp,0,B⟩
  let d : FDHRuntimeInit.input.D a := ⟨r,fit⟩
  have eq : route.value a d=encodeTuple [encodeTuple [tp,pk],x,encodeTuple [x,r]] := by
    have sel (u v y n : Wire FDHRuntimeInit.input) :
      (IDMarkedDispatch.choose u v y n).value a d=(if u.value a d=v.value a d then y.value a d else n.value a d) := rfl
    simp only [route,tuple_value,List.map_cons,List.map_nil,sel,value_at]
    cases hit : s.2.table.lookup q <;>
      simp [row,rootFor,r,x,a,d,FDHRuntimeInit.paramsWire,FDHRuntimeInit.constant,
        FDHRuntimeInit.input,literal,IDHostCircuit.root,FDHRuntimeLookup.store,hit,resultWord,nth_tuple,List.getD]
  have b := route.fits a d
  rw [eq] at b
  change ((route.gate a).M.andThenLin (FDHRuntimeImage.machine (route.gate a).bound M)).run (FDHRuntimeInit.input.word a d)=_
  rw [Machine.run_andThenLin,route.run,eq,PMF.pure_bind,FDHRuntimeImage.run _ _ _ _ _ _ b]

theorem uniform : ∃ K d : ℕ,∀ (tp : Word) B (M : Machine),
    (machine tp B M).cost≤K*(tp.length+B+M.cost+1)^d := by
  let W := fun i : (Word × ℕ × Machine) => i.1.length+i.2.1+i.2.2.cost
  have t : Poly W (fun i => i.1.length) := linear (by intro x;dsimp [W];omega)
  have b : Poly W (fun i => i.2.1) := linear (by intro x;dsimp [W];omega)
  have m : Poly W (fun i => i.2.2.cost) := linear (by intro x;dsimp [W];omega)
  obtain ⟨C,e,h⟩ := route.cost
  have g : Poly W (fun i => (route.gate ⟨i.1,0,i.2.1⟩).bound) :=
    ((const C).mul (((t.add b).add (const 1)).pow e)).of_le
      (fun i => by simpa [FDHRuntimeInit.width] using h ⟨i.1,0,i.2.1⟩)
  obtain ⟨D,k,l⟩ := FDHRuntimeImage.uniform
  have im := ((const D).mul (((g.add m).add (const 1)).pow k)).of_le
    (fun i => l (route.gate ⟨i.1,0,i.2.1⟩).bound i.2.2)
  have c : Poly W (fun i => (machine i.1 i.2.1 i.2.2).cost) :=
    (((const 500000).mul (g.of_le (fun i => (route.gate ⟨i.1,0,i.2.1⟩).cost))).mul im).of_le
      (fun i => Machine.cost_andThenLin_le_mul ..)
  obtain ⟨K,d,h⟩ := c
  exact ⟨K,d,fun tp B M => h (tp,B,M)⟩
end Foundations.FDHCacheEvaluation
