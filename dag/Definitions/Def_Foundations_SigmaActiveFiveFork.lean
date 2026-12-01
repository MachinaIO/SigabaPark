import Definitions.Def_Foundations_SigmaActiveFiveInstall
import Definitions.Def_Foundations_IDClosedRewind

/-! A single oracle-free native machine forks the compiled active
attacker and runs a caller-supplied special-extraction backend. -/
namespace Foundations.SigmaActiveFiveFork
open SigabaNeo Cslib SigmaActiveFive MerkleBounds
noncomputable def inverter (p : ID.Params) (v : Parts) (N L h w : ℕ) (A : Machine 5) (E : Machine) :=
  IDClosedRewind.inverter p h w (machine v N L A (false,[])) E
theorem mark (p : ID.Params) (v : Parts) (N L h w : ℕ) (A : Machine 5) (y : W) (wide : y.length=w) :
    let B := machine v N L A (false,[])
    Nonempty (SchnorrID.MachSim B (IDClosedRewind.input p y) y h (IDClosedRewind.source p h B)
      (IDClosedRewind.mark p h B) (IDClosedRewind.clock p h w B)) :=
  IDClosedRewind.simulation p h w _ y wide
theorem execution (p : ID.Params) (v : Parts) (N L h w : ℕ) (A : Machine 5) (E : Machine) (y : W) :
    let B := machine v N L A (false,[])
    let S := IDClosedRewind.source p h B
    (inverter p v N L h w A E).run y =
      (SigmaMachineRewind.first S (IDClosedRewind.mark p h B) (IDClosedRewind.clock p h w B) y).bind fun s =>
        (SigmaMachineRewind.rest S y s).bind fun a =>
          (SigmaMachineRewind.rest S y s).bind fun b => E.run (encodeTuple [a,b]) :=
  SigmaMachineRewind.run _ _ _ _ E
structure Args where
  p : ID.Params
  v : Parts
  N : ℕ
  L : ℕ
  h : ℕ
  w : ℕ
  A : Machine 5
  E : Machine
def size (i : Args) := i.v.start.cost+i.v.answer.cost+i.N+i.L+i.A.cost+i.h+i.w+i.E.cost
theorem uniform : ∃ K d : ℕ,∀ i : Args,(inverter i.p i.v i.N i.L i.h i.w i.A i.E).cost≤K*(size i+1)^d := by
  have base : Poly size (fun i => i.v.start.cost+i.v.answer.cost+i.N+i.L+i.A.cost) := linear (by intro i;unfold size;omega)
  obtain ⟨C,d,hc⟩ := SigmaActiveFiveCost.uniform
  have compiled := (((MerkleBounds.const C).mul ((base.add (MerkleBounds.const 1)).pow d))).of_le
    (fun i => hc i.v i.N i.L i.A false)
  have dims : Poly size (fun i => i.w+i.h+1) := linear (by intro i;unfold size;omega)
  have ex : Poly size (fun i => i.E.cost) := linear (by intro i;unfold size;omega)
  apply Poly.of_le _ (fun i : Args => IDClosedRewind.cost i.p i.h i.w (machine i.v i.N i.L i.A (false,[])) i.E)
  with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.mul | apply Poly.pow
end Foundations.SigmaActiveFiveFork
