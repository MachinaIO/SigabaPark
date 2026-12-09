import Definitions.Def_Foundations_FDHRuntimeWires
import Definitions.Def_Foundations_FDHNativeCost

/-! # Evaluating the TDF under a runtime key while retaining the inversion store
Only the forward evaluator is installed. The key, root, and private simulation
state are separately framed at runtime. No part of the public key or challenge
image is charged as nonuniform advice. -/
namespace Foundations.FDHRuntimeImage
open SigabaNeo Cslib ROM IDHostCircuit MerkleBounds FDHRuntimeWires
open SigabaNeo.Tape SigabaNeo.Tape.Prog GlueP GGMHM ElGamalM
noncomputable def prep := tupleW [tupleW [(field 0).atField 0,(field 0).atField 1,field 1],field 2]
noncomputable def machine (B : ℕ) (M : Machine) :=
  let front := prep.gate B
  front.M.andThenLin (Carry.onFirst (HashAuthMachine.decoded M) front.bound)

theorem run (B : ℕ) (M : Machine) (pw pk root st : Word)
    (fit : (encodeTuple [encodeTuple [pw,pk],root,st]).length≤B) :
    (machine B M).run (encodeTuple [encodeTuple [pw,pk],root,st]) =
      (M.run (encodeTuple [pw,pk,root])).map (fun w => encodeTuple [StreamCipher.dec1 w,st]) := by
  let d : FDHRuntimeWires.input.D B := ⟨_,fit⟩
  have value : prep.value B d=encodeTuple [encodeTuple [pw,pk,root],st] := by
    simp [prep,tuple_value,field,value_at,raw,IDHostCircuit.root,FDHRuntimeWires.input,d,nth_tuple,List.getD]
  have bound := prep.fits B d
  rw [value] at bound
  change (machine B M).run (FDHRuntimeWires.input.word B d)=_
  rw [machine,Machine.run_andThenLin,prep.run,value,PMF.pure_bind,encodeTuple_cons,Carry.run_onFirst (HashAuthMachine.decoded M) (prep.gate B).bound (encodeTuple [pw,pk,root]) (encodeTuple [st]) (by simpa only [encodeTuple_cons] using bound),
    HashAuthMachine.run_decoded,PMF.map_comp]
  rfl

theorem uniform : ∃ K d : ℕ,∀ B (M : Machine),(machine B M).cost≤K*(B+M.cost+1)^d := by
  let W := fun x : ℕ × Machine => x.1+x.2.cost
  have c (i : ℕ) : Poly W (fun _ => i) := MerkleBounds.const i
  have b : Poly W Prod.fst := linear (by intro x;dsimp [W];omega)
  have m : Poly W (fun x => x.2.cost) := linear (by intro x;dsimp [W];omega)
  obtain ⟨C,e,hh⟩ := prep.cost
  have front := ((c C).mul ((b.add (c 1)).pow e)).of_le (fun x => hh x.1)
  have t : Poly W (fun x => x.2.time) := m.of_le (fun x => x.2.time_le_cost)
  have dec : Poly W (fun x => (HashAuthMachine.decoded x.2).cost) := by
    apply Poly.of_le _ (fun x => Machine.cost_andThenLin_le_mul ..)
    apply Poly.mul ((c 500000).mul m)
    apply Poly.of_le _ (fun x => cost_boundedM_le _ (lf_dec1P ..) _)
    simp only [HashAuthMachine.decoded,HashAuthMachine.decodeP,pcount_dec1P]
    repeat' first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.add | with_reducible apply Poly.mul | with_reducible apply Poly.pow
  have carry := ((((c 4).mul front).add (c 15921400)).mul dec).of_le (fun x => Carry.cost_onFirst_le ..)
  have all : Poly W (fun x => (machine x.1 x.2).cost) :=
    (((c 500000).mul (front.of_le (fun x => (prep.gate x.1).cost))).mul carry).of_le (fun x => Machine.cost_andThenLin_le_mul ..)
  obtain ⟨K,d,g⟩ := all
  exact ⟨K,d,fun B M => g (B,M)⟩
end Foundations.FDHRuntimeImage
