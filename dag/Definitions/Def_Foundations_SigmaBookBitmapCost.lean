import Definitions.Def_Foundations_SigmaBookBitmap

namespace Foundations.SigmaBookBitmapCost
open SigabaNeo Cslib SigmaBookBitmap RSAHashWires RSAHashStages GQTape ShamirRoot MerkleBounds GQCost
structure Arg where
  A : Machine 1
  input : List Bool
  g : ℕ
  B : ℕ
  h : ℕ
def size (i : Arg) := i.A.cost+i.input.length+i.g+i.B+i.h

theorem tupleBound (n : ℕ) (ks : List ℕ) (es : List Expr) (m : ℕ) (H : ∀ e∈es,width n ks e≤m) :
    width n ks (tuple es)≤es.length*(2*m+1) := by
  induction es with
  | nil => simp [tuple,width]
  | cons e es ih =>
    have hw := H e (by simp)
    have rest := ih (fun x hx => H x (by simp [hx]))
    simp only [tuple,width,List.length_cons,Nat.succ_mul]
    simp only [Nat.zero_mul,Nat.zero_add,←two_mul] at *
    omega
theorem bankBound (n B h : ℕ) (ks : List ℕ) : width n ks (bank B h)≤B*(2*h+1) := by
  unfold bank
  simpa using tupleBound n ks (List.ofFn fun j : Fin B => block h j) h (by
    intro e he
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp he
    exact min_le_left ..)
theorem uniform : ∃ K d : ℕ,∀ i : Arg,(bitmap i.A i.input i.g i.B i.h).cost≤K*(size i+1)^d := by
  have a : Poly size (fun i => i.A.cost) := linear (by intro i;unfold size;omega)
  have x : Poly size (fun i => i.input.length) := linear (by intro i;unfold size;omega)
  have g : Poly size Arg.g := linear (by intro i;unfold size;omega)
  have b : Poly size Arg.B := linear (by intro i;unfold size;omega)
  have h : Poly size Arg.h := linear (by intro i;unfold size;omega)
  have n : Poly size (fun i => SigmaBookBitmap.cap i.g i.input) := ((MerkleBounds.const 2).mul (g.add x)).add (MerkleBounds.const 2)
  let l := fun i : Arg => [i.g,i.B*i.h]
  have data : Poly size (fun i => width (bytes (l i)) (l i) (bank i.B i.h)) :=
    (b.mul (((MerkleBounds.const 2).mul h).add (MerkleBounds.const 1))).of_le (fun _ => bankBound ..)
  have prepP : Poly size (fun i => (SigmaBookBitmap.prep i.g i.B i.h i.input).bound) := by
    apply rt
    all_goals simp only [assemble,tuple,width,bytes,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,
      List.getElem?_cons_zero,Option.getD_some]
    all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.mul | apply Poly.add
    exact (b.mul (((MerkleBounds.const 2).mul h).add (MerkleBounds.const 1))).of_le (fun _ => bankBound ..)
  let m := fun i : Arg => (⟨i.A,SigmaBookBitmap.cap i.g i.input,i.B,i.h⟩ : IDCompiledCost.Arg)
  have source : Poly size (fun i => IDCompiledCost.size (m i)) := ((a.add n).add b).add h
  obtain ⟨V,e,hv⟩ := IDCompiledCost.compiled
  have pass := (((MerkleBounds.const V).mul ((source.add (MerkleBounds.const 1)).pow e))).of_le (fun i => hv (m i))
  have prepCost := prepP.of_le (fun i => Stage.cost (SigmaBookBitmap.prep i.g i.B i.h i.input))
  have log : Poly size (fun i => (logMachine i.A i.input i.g i.B i.h).cost) :=
    (((MerkleBounds.const 500000).mul prepCost).mul pass).of_le (fun _ => Machine.cost_andThenLin_le_mul ..)
  obtain ⟨U,d,hu⟩ := SigmaReplayFixedWidth.uniform
  exact (((MerkleBounds.const U).mul (((b.add log).add (MerkleBounds.const 1)).pow d))).of_le
    (fun i => hu i.B (logMachine i.A i.input i.g i.B i.h))
end Foundations.SigmaBookBitmapCost
