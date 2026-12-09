import Definitions.Def_Foundations_RSAFDHLiveRow
import Definitions.Def_Foundations_RSARevealEquipment
import Definitions.Def_Foundations_QFetchU

/-! # Uniform cost of adaptive RSA-FDH fresh-row generation
The polynomial charges the bounded retrier, the empty-row timeout branch,
the runtime modular evaluator, and the returned correlated blinding record. -/
namespace Foundations.RSAFDHLiveRowCost
open SigabaNeo Cslib MerkleBounds RSAHashStages RSAHashWires RSARevealInverterCost
open RSARevealLayoutCost RSAFDHLiveRow
structure Input where
  rp : RSA.Params
  b : ℕ
  T : ℕ
  marked : Bool
noncomputable def dummy := QFetchU.machine [] 0 blank.M
noncomputable def args (x : Input) : Arg := ⟨dummy,x.rp,∅,x.b,x.T,[x.marked]⟩
def width (x : Input) := 2*x.rp.primeBits+x.rp.e.size+x.T
abbrev R := Poly width
private theorem pull {f : Arg → ℕ} (hf : Q f) : R (fun x => f (args x)) := by
  obtain ⟨C,d,h⟩ := hf
  have z : R width := linear (fun _ => Nat.le_succ _)
  have sz : R (fun x => dim (args x)) := ((const dummy.cost).add (z.add (const 1))).of_le (by
    intro x;dsimp [dim,args,k,w,width];omega)
  exact ((const C).mul ((sz.add (const 1)).pow d)).of_le (fun x => h (args x))
private theorem seqCost {M Q : Input → Machine} (a : R (fun x => (M x).cost)) (b : R (fun x => (Q x).cost)) :
    R (fun x => ((M x).andThenLin (Q x)).cost) :=
  (((const 500000).mul a).mul b).of_le (fun _ => Machine.cost_andThenLin_le_mul ..)

theorem uniform : ∃ K d : ℕ,∀ x : Input,
    (RSAFDHLiveRow.machine (2*x.rp.primeBits) x.rp.e x.b x.T x.marked).cost≤K*(width x+1)^d := by
  change R _
  let l := fun x => w (args x)
  let retryM := fun x => retry (args x)
  let p := fun x => post (l x) (args x).rp.e x.marked
  have hw : R l := pull widths.1
  have he := pull widths.2.2.1
  have hn := pull sizeN
  have r := pull RSARevealEquipment.retryCost
  have tag := pull RSARevealEquipment.timeout
  have pre := (pull inputCost).of_le (fun x => (inputR (args x)).cost)
  have dropCost := (pull dropped).of_le (fun x => (drop (args x)).cost)
  have img : R (fun x => (image (l x) (args x).rp.e).bound) :=
    (const _).mul (((hw.add he).add (const 1)).pow 4)
  have bytesP : R (fun x => bytes [l x,l x,l x]) := by
    simp only [bytes,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,add_zero]
    exact ((const 2).mul (hw.add (hw.add hw))).add (const 3)
  have argP : R (fun x => RSAHashWires.width (bytes [l x,l x,l x]) [l x,l x,l x] (arg (l x) x.marked)) := by
    apply (((const 3).mul (((const 2).mul hw).add (const 1)))).of_le
    intro x
    apply RSARevealLayoutCost.tupleSize
    intro v hv
    cases hit : x.marked <;> simp [arg,hit] at hv <;> rcases hv with rfl|rfl|rfl <;> simp [RSAHashWires.width]
  have postBound : R (fun x => (p x).bound) := GQCost.sv _ _ _ bytesP argP img
  have good := seqCost dropCost (postBound.of_le (fun x => (p x).cost))
  obtain ⟨C,d,price⟩ := SigmaOrClosedChoice.uniform
  let branches := fun x => SigmaOrClosedChoice.Input.mk 0 (N (args x)+1) 1 ((drop (args x)).M.andThenLin (p x).M) blank.M
  have arms : R (fun x => SigmaOrClosedChoice.size (branches x)) :=
    ((((const 0).add (hn.add (const 1))).add (const 1)).add good).add (const blank.M.cost)
  have gate := seqCost tag (((const C).mul ((arms.add (const 1)).pow d)).of_le (fun x => price (branches x)))
  let F := fun x => (retryM x).time+4*l x+2
  have f : R F := ((r.of_le (fun x => (retryM x).time_le_cost)).add ((const 4).mul hw)).add (const 2)
  have cap : R (fun x => RevocationTree.Batch.capacity (F x) (1+2)) :=
    (const 3).mul (((const 2).mul f).add (const 1))
  have rot := ((const _).mul ((((const 16).mul cap).add (const 20)).pow 2)).of_le
    (fun x => RevocationTree.Batch.rotate_cost (RevocationTree.Batch.capacity (F x) (1+2)))
  apply seqCost pre
  apply Poly.of_le _ (fun x => RevocationTree.Batch.machine_cost (retryM x)
    (RSARevealTimeoutDriver.gate (l x) 1 (p x).M) (F x) 1 2)
  apply Poly.mul _ (r.pow 6)
  exact ((const _).mul (((((cap.add (const 1)).add rot).add gate).add (const 1)).pow 8)).of_le
    (fun _ => GGMHM.loopC_le ..)
end Foundations.RSAFDHLiveRowCost
