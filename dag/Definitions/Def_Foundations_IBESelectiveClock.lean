import Definitions.Def_Foundations_IBESelectivePrelude
import Definitions.Def_Foundations_CramerShoup_RedJointCost
import Definitions.Def_Foundations_GQCost
/-! # Uniform cost of the registration prelude and the supplied port machines -/
namespace Foundations.IBESelectiveClock
open SigabaNeo SigabaNeo.Tape.Prog CSM MRoutine EtMR NonceRouteWorkspace MerkleBounds
open ROMStatefulDriver
abbrev F := Plan 4 3
noncomputable def processors (f : F) := ∑ i,((headM f i).cost+(tailM f i).cost)
theorem powers (f : F) (B : ℕ) (hh : ∀ i,(headM f i).cost≤B ∧ (tailM f i).cost≤B) :
    3^tapes f ≤ (B^2)^4 := by
  unfold ROMStatefulDriver.tapes
  rw [←Finset.prod_pow_eq_pow_sum]
  calc
    _ ≤ ∏ _i : Fin 4,B^2 := by
      apply Finset.prod_le_prod'
      intro i _
      rw [pow_add,pow_two]
      exact Nat.mul_le_mul ((pow_tapes_le _).trans (hh i).1) ((pow_tapes_le _).trans (hh i).2)
    _ = _ := by simp

noncomputable def scale (f : F) (D : Machine 4) (out : ℕ) :=
  let B:=width f D.time out []
  space B+D.time+out+B+100

theorem bound (f : F) (D : Machine 4) (out : ℕ) :
    (ROMStatefulDriver.machine f D out []).cost ≤
      RedJointCost.factorFor 4 3*(4*scale f D out+(scale f D out^2)^4)^20*D.cost := by
  let B := width f D.time out []
  let X := scale f D out
  let Y := 4*X+(X^2)^4
  have hB : B≤X := by dsimp [X,scale,B];omega
  have hX : 1≤X := by dsimp [X,scale,B];omega
  have hY : X≤Y := by unfold Y;omega
  have hV : space B≤X := by dsimp [X,scale,B];omega
  have hn : nn (carrier B)≤X := by dsimp [X,scale,B,space];omega
  have ht : D.time≤X := by dsimp [X,scale,B];omega
  have bc (i : Fin 4) := limits f i D.time out []
  have h (i : Fin 4) : (ports f D.time out [] i).time ≤ 1000000*X^2 ∧
      Fintype.card (ports f D.time out [] i).State≤1000000*X^2 := by
    cases tag : (f i).channel with
    | none =>
      simpa only [ports,tag] using RedJointCost.local_bound (carrier B) 3 (pad f) (headM f i) (bc i).2.2.1
        D.time (space B) X false hX hn ht hV ((bc i).1.trans hB)
    | some op =>
      simpa only [ports,tag] using RedJointCost.exchange (carrier B) op (pad f) (headM f i) (tailM f i)
        (bc i).2.2.1 (bc i).2.2.2 D.time out (space B) X false hX hn ht hV ((bc i).1.trans hB) ((bc i).2.1.trans hB)
  have pow := powers f X (fun i => ⟨(bc i).1.trans hB,(bc i).2.1.trans hB⟩)
  have times := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (h i).1)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at times
  have six : 4*X≤Y := by unfold Y;omega
  have sum : clock f D.time out [] ≤ 1000000*Y^2 := by
    apply times.trans
    have rhs := Nat.pow_le_pow_left six 2
    nlinarith
  have fac := RedJointCost.factorFor_le (ports f D.time out []) (clock f D.time out []) B Y (by omega)
    (pow.trans (by unfold Y;omega)) (fun i => (h i).2.trans (by gcongr)) sum (by omega)
  exact (ROMStatefulDriver.cost f D out []).trans (Nat.mul_le_mul_right _ fac)

open IBESelectivePrelude
structure Inputs where
  p : IBE.Params
  st : ROM.Word
  d : ROM.Word
  out : ℕ
  F : Plan 3 3
  A : Machine 3
noncomputable def measure (i : Inputs) := processors (plan i.p i.st i.d i.out i.F)+i.A.cost+(IBE.paramsWord i.p).length+i.out
theorem uniform : ∃ C e : ℕ,∀ i : Inputs,
    (reducer i.p i.st i.d i.out i.F i.A).cost≤C*(measure i+1)^e := by
  change Poly measure _
  have ps : Poly measure (fun i => processors (plan i.p i.st i.d i.out i.F)) := linear (by intro i;unfold measure;omega)
  have a : Poly measure (fun i => i.A.cost) := linear (by intro i;unfold measure;omega)
  have n : Poly measure (fun i => (IBE.paramsWord i.p).length) := linear (by intro i;unfold measure;omega)
  have l : Poly measure Inputs.out := linear (by intro i;unfold measure;omega)
  let D := fun i : Inputs => QFetchU.machine [] (2*((IBE.paramsWord i.p).length+i.out)+2) i.A
  have df : Poly measure (fun i => QFetchU.factor 3 0 (2*((IBE.paramsWord i.p).length+i.out)+2)) := by
    unfold QFetchU.factor
    with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul
  have dc : Poly measure (fun i => (D i).cost) := (df.mul a).of_le (fun i => QFetchU.machine_cost [] _ i.A)
  have dt := dc.of_le (fun i => (show (D i).time ≤ (D i).cost by unfold Machine.cost;omega))
  have B : Poly measure (fun i => width (plan i.p i.st i.d i.out i.F) (D i).time i.out []) := by
    exact (((((dt.add l).add (MerkleBounds.const 0)).add ps).add (MerkleBounds.const 10)))
  have nnB := ((MerkleBounds.const (nn (carrier 0))).add ((MerkleBounds.const 4096).mul B)).of_le
    (fun i => (width_eq (width (plan i.p i.st i.d i.out i.F) (D i).time i.out [])).le)
  have sp := (((MerkleBounds.const 4).mul nnB).add (MerkleBounds.const 4)).add B
  have X : Poly measure (fun i => scale (plan i.p i.st i.d i.out i.F) (D i) i.out) := ((((sp.add dt).add l).add B).add (MerkleBounds.const 100))
  exact (((MerkleBounds.const (RedJointCost.factorFor 4 3)).mul
    ((((MerkleBounds.const 4).mul X).add ((X.pow 2).pow 4)).pow 20)).mul dc).of_le (fun i => bound (plan i.p i.st i.d i.out i.F) (D i) i.out)

end Foundations.IBESelectiveClock
