import Definitions.Def_Foundations_FSDDHExperiment

/-! # Uniform full-input cost of the DDH decision machine
The polynomial accounts for routing the three raw group words, obtaining
the adaptive messages, multiplying by the DDH mask and resuming the test.
Both stage machines contribute their own description lengths and clocks. -/
namespace Foundations.FSDDHCost
open SigabaNeo Cslib MerkleBounds GQTape GQCost FSDDHMachine RSAHashStages RSAHashWires
structure Input where
  P : DLog.ZpParams
  z : ℕ
  b : Bool
  M : Machine
  D : Machine

def size (i : Input) := i.P.width+i.z+i.M.cost+i.D.cost
private abbrev Q (f : Input → ℕ) := Poly size f
private abbrev c (a : ℕ) : Q (fun _ => a) := MerkleBounds.const a

theorem uniform : ∃ K d : ℕ,∀ i : Input, (driver i.P i.z i.b i.M i.D).M.cost ≤ K*(size i+1)^d := by
  have w : Q (fun i => i.P.width) := linear (by intro i;unfold size;omega)
  have z : Q Input.z := linear (by intro i;unfold size;omega)
  have m : Q (fun i => i.M.cost) := linear (by intro i;unfold size;omega)
  have d : Q (fun i => i.D.cost) := linear (by intro i;unfold size;omega)
  have n := (c 3).mul w
  have packet := (z.add w).add w
  have byte3 : Q (fun i => bytes [i.P.width,i.P.width,i.P.width]) := by
    simp only [bytes,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil]
    with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul
  have byte4 : Q (fun i => bytes (widths i.P.width i.z)) := by
    simp only [widths,bytes,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil]
    with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul
  have byte5 : Q (fun i => bytes ((2*i.P.width+1)::widths i.P.width i.z)) := by
    simp only [widths,bytes,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil]
    with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul
  have splitW : Q (fun i => width (3*i.P.width) [] (split i.P.width)) := byte3.of_le (fun i => by
    simp [split,rawFields,tuple,width,bytes];omega)
  have load : Q (fun i => (routeN (3*i.P.width) [] (split i.P.width)).bound) := wire n splitW
  have msg : Q (fun i => (save [i.P.width,i.P.width,i.P.width] (.reg 0) (SigmaParallel.stage i.M)).bound) := sv _ _ _ byte3 w m
  have W : Q (fun i => width (bytes (widths i.P.width i.z)) (widths i.P.width i.z) (args i.P i.z i.b)) :=
    ((c 8).mul (w.add (c 2))).of_le (fun i => by
      simp [args,takeM,widths,tuple,width,SigabaNeo.Lattices.Algo.length_toBits];omega)
  have ar : Q (fun i => (arithmetic i.P.width).bound) := (c RSATDF.FSI.costF).mul (((w.add (c 1)).add (c 1)).pow 4)
  have mult := sv (fun i : Input => widths i.P.width i.z) (fun i => args i.P i.z i.b) (fun i => arithmetic i.P.width) byte4 W ar
  have outW : Q (fun i => width (bytes ((2*i.P.width+1)::widths i.P.width i.z))
      ((2*i.P.width+1)::widths i.P.width i.z) (endArgs i.P.width i.z)) :=
    ((c 8).mul ((w.add z).add (c 2))).of_le (fun i => by simp [endArgs,tuple,width,widths];omega)
  have endR := rt _ _ byte5 outW
  exact ((sqStage load (sqStage msg (sqStage mult (sqStage endR d)))).of_le (fun i => (driver i.P i.z i.b i.M i.D).cost))
end Foundations.FSDDHCost
