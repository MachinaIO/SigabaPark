import Definitions.Def_Foundations_IDHostSchedule
/-! # Selecting a fork transcript and invoking the supplied extractor on tape
The ordinary input is a pair of the scheduler result and a pair containing
the parameter word and encoded public statement. -/
namespace Foundations.IDHostPost
open SigabaNeo SigabaNeo.Tape Cslib Turing.MultiTapeTM IDHostCircuit MerkleBounds
structure Arg where
  n : ℕ
  r : ℕ
  E : Machine
def size (i : Arg) := i.n+i.r+i.E.cost
def input : Input Arg size where
  D := fun i => {w : W // w.length ≤ i.n}
  word := fun _ w => w.val
  cap := Arg.n
  fits := fun _ w => w.property
  poly := linear (by intro i;unfold size;omega)
theorem pr : Poly size Arg.r := linear (by intro i;unfold size;omega)
def args (r : ℕ) (packet : W) :=
  let sch := nth 0 packet
  let aux := nth 1 packet
  let second := nth 0 sch
  let saved := nth 1 sch
  let first := nth 0 saved
  let banks := nth 1 saved
  let o := nth 0 first
  let index := nth 0 o
  let get := IDHostSelect.walk r index
  encodeTuple [nth 0 aux,nth 1 aux,get (nth 2 (nth 1 first)),get (nth 1 banks),nth 1 o,
               get (nth 2 banks),nth 1 (nth 0 second)]
noncomputable def prep : Wire input :=
  let packet := root input
  let sch := packet.atField 0
  let aux := packet.atField 1
  let second := sch.atField 0
  let saved := sch.atField 1
  let first := saved.atField 0
  let banks := saved.atField 1
  let o := first.atField 0
  let get := lookup Arg.r pr (o.atField 0)
  tupleW [aux.atField 0,aux.atField 1,get ((first.atField 1).atField 2),get (banks.atField 1),o.atField 1,
          get (banks.atField 2),(second.atField 0).atField 1]
theorem prep_value (i : Arg) (w : input.D i) : prep.value i w=args i.r (input.word i w) := by
  unfold prep;rw [tuple_value]
  simp only [List.map_cons,List.map_nil,value_at]
  rfl
noncomputable def machine (i : Arg) := (prep.gate i).M.andThenLin i.E
theorem execution (i : Arg) (w : W) (hw : w.length ≤ i.n) :
    (machine i).run w=i.E.run (args i.r w) := by
  have law := (prep.run i ⟨w,hw⟩).trans (congrArg PMF.pure (prep_value i ⟨w,hw⟩))
  rw [machine,Machine.run_andThenLin,show (prep.gate i).M.run w=PMF.pure (args i.r w) from law,PMF.pure_bind]
theorem uniform : ∃ K d : ℕ,∀ i : Arg,(machine i).cost≤K*(size i+1)^d := by
  have he : Poly size (fun i => i.E.cost) := linear (by intro i;unfold size;omega)
  exact (((const 500000).mul prep.cost).mul he).of_le (fun i => (Machine.cost_andThenLin_le_mul ..).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (prep.gate i).cost)))
end Foundations.IDHostPost
