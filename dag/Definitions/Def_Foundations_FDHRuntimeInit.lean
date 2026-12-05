import Definitions.Def_Foundations_FDHRuntimePhase

/-! # Initializing the native inverter from a genuine TDF challenge
Only the public signature parameters, guessed query index and length budget
enter the finite control. The public key and image are parsed from the TDF
one-wayness game's ordinary input, and the initial root cache is empty. -/
namespace Foundations.FDHRuntimeInit
open SigabaNeo Cslib ROM IDHostCircuit MerkleBounds
open SigabaNeo.Tape.Prog GGMHM GlueP ElGamalM
structure Args where
  sigParams : Word
  index : ℕ
  B : ℕ
def width (a : Args) := a.sigParams.length+a.index+a.B
def input : Input Args width where
  D := fun a => {w : Word // w.length≤a.B}
  word := fun _ w => w.val
  cap := Args.B
  fits := fun _ w => w.property
  poly := linear (by intro x;dsimp [width];omega)

noncomputable def constant (v : Args → Word) (h : Poly width (fun a => (v a).length)) : Wire input where
  value := fun a _ => v a
  gate := fun a => (literal input (v a)).gate a
  run := fun a d => (literal input (v a)).run a d
  cost := by
    change Poly width (fun a => KM*(a.B+pcount (putW (41 : Fin 42) (v a))+1)^2)
    simp only [pcount_putW]
    have b : Poly width Args.B := input.poly
    repeat' first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.add | with_reducible apply Poly.mul | with_reducible apply Poly.pow

noncomputable def paramsWire := constant Args.sigParams (linear (by intro a;dsimp [width];omega))
noncomputable def rank := constant (fun a => List.replicate a.index true) (linear (by intro a;simp [width];omega))
noncomputable def init :=
  let src := root input
  let nil := literal input []
  tupleW [tupleW [paramsWire,src.atField 1],src.atField 2,nil,rank,nil]
noncomputable def machine (a : Args) := (init.gate a).M
theorem run (a : Args) (tp pk y : Word) (fit : (encodeTuple [tp,pk,y]).length≤a.B) :
    (machine a).run (encodeTuple [tp,pk,y]) =
      PMF.pure (encodeTuple [encodeTuple [a.sigParams,pk],y,[],List.replicate a.index true,[]]) := by
  let d : input.D a := ⟨_,fit⟩
  apply (init.run a d).trans
  simp [init,tuple_value,value_at,root,input,d,paramsWire,rank,constant,literal,nth_tuple,List.getD]

theorem uniform : ∃ K d : ℕ,∀ a : Args,(machine a).cost≤K*(width a+1)^d := by
  obtain ⟨K,d,h⟩ := init.cost
  exact ⟨K,d,fun a => (init.gate a).cost.trans (h a)⟩
end Foundations.FDHRuntimeInit
