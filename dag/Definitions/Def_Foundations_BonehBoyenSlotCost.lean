import Definitions.Def_Foundations_BonehBoyenSlotQueue
import Definitions.Def_Foundations_Impl_GenericThresholdSig_BlameCost

/-! The map loop charges the scalar accumulator once in its transition
description and uses the number of scheduled rows in its clock. -/
namespace Foundations.BonehBoyen.SlotCost
open SigabaNeo Cslib ShamirRoot RSAHashStages RSAHashWires PuncturedPoints GenericThresholdSig MerkleBounds
structure Input where
  P : CP
  d : ℕ
  b : F P
  us : List (F P)
def n (i : Input) := i.us.length
def raw (i : Input) := (SearchWrapper.lengths i.P.val i.d true).sum
def rowsWidth (i : Input) := width (raw i) [] (tuple (i.us.map (SlotWorker.job i.P i.b i.us)))
def outWidth (i : Input) := SlotQueue.sizeOut i.P (n i)
noncomputable def size (i : Input) := n i + raw i + rowsWidth i + outWidth i + PowerCost.size ⟨i.P,n i-1⟩
abbrev B := Poly size
theorem uniform : ∃ K d : ℕ,∀ i : Input,
    (SlotQueue.machine i.P i.d i.b i.us).cost≤K*(size i+1)^d := by
  change B _
  have N : B n := linear (by intro i;unfold size;omega)
  have L : B raw := linear (by intro i;unfold size;omega)
  have W : B rowsWidth := linear (by intro i;unfold size;omega)
  have O : B outWidth := linear (by intro i;unfold size;omega)
  have S : B (fun i => PowerCost.size ⟨i.P,n i-1⟩) := linear (by intro i;unfold size;omega)
  obtain ⟨k,e,h⟩ := PowerCost.uniform
  have acc := ((const k).mul ((S.add (const 1)).pow e)).of_le (fun i => h ⟨i.P,n i-1⟩)
  let init := fun i : Input => SlotQueue.queue i.P i.d i.b i.us
  have q : B (fun i => (init i).bound) := GQCost.wire L W
  have w : B (fun i => (SlotWorker.worker i.P (n i) (init i).bound).bound) :=
    (((const 4).mul q).add (const 15921400)).mul acc
  have fin := ((const GGMHM.KM).mul ((O.add (const 2)).pow 2)).of_le (fun i => GGMHM.cost_idM_le (outWidth i))
  exact KeyGenTape.seqCost (q.of_le fun i => (init i).cost)
    (BlameTape.map_cost (w.of_le fun i => (SlotWorker.worker i.P (n i) (init i).bound).cost) fin q N)
end Foundations.BonehBoyen.SlotCost
