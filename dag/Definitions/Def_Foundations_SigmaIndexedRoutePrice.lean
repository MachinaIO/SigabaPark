import Definitions.Def_Foundations_SigmaIndexedReplay
import Definitions.Def_Foundations_SigmaParsedKeepPrice

namespace Foundations.SigmaIndexedClock
open SigabaNeo ShamirRoot MerkleBounds RSAHashStages RSAHashWires
open SigmaAdaptiveSchedule (Config)
open SigmaIndexedRows SigmaOrRawClockRules
abbrev Args := Config × ℕ
def size (a : Args) := SigmaAdaptiveOnlineCost.size a.1+a.2
theorem routing : Poly size (fun a => (rearrange a.1 a.2).bound) := by
  have orig : Poly size (fun x => SigmaAdaptiveOnlineCost.size x.1) := linear (fun x => by unfold size;omega)
  have resp : Poly size Prod.snd := linear (fun x => by unfold size;omega)
  have coord (f : Config → ℕ) (hf : SigmaAdaptiveOnlineCost.P f) : Poly size (fun a => f a.1) :=
    substitute (z:=size) (sz:=SigmaAdaptiveOnlineCost.size) f Prod.fst hf orig
  have g := coord _ SigmaAdaptiveOnlineCost.g
  have n := coord _ SigmaAdaptiveOnlineCost.n
  have b := coord _ SigmaAdaptiveOnlineCost.b
  have h := coord _ SigmaAdaptiveOnlineCost.h
  have body : Poly size (fun a => SigmaOriginalRows.width a.1 a.2) := b.add (b.mul resp)
  have catP (a : Args) (N : ℕ) (ks : List ℕ) :
      RSAHashWires.width N ks (joined a.1 a.2)≤a.1.i.B*(a.1.i.B+(a.1.h+a.2)) := by
    unfold joined
    apply (SigmaAdaptiveTransposeCost.concat N ks _ (a.1.i.B+(a.1.h+a.2)) ?_).trans
    · simp
    · intro e he;obtain ⟨j,rfl⟩ := List.mem_ofFn.mp he
      change (SigmaReplayTapeLayout.selector j).length + _ ≤ _
      simp only [SigmaReplayTapeLayout.selector,List.length_ofFn]
      exact Nat.add_le_add_left (Nat.add_le_add (min_le_left ..) (min_le_left ..)) _
  let ks := fun a : Args => [SigmaOriginalRows.width a.1 a.2,a.1.i.g,a.1.i.n]
  have inputs : Poly size (fun a => bytes (ks a)) := by
    simp only [ks,bytes,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil]
    with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul
  have joinedP : Poly size (fun a => RSAHashWires.width (bytes (ks a)) (ks a) (joined a.1 a.2)) :=
    (b.mul (b.add (h.add resp))).of_le (fun a => catP a _ _)
  have takeP : Poly size (fun a => min a.1.i.B (SigmaOriginalRows.width a.1 a.2)) :=
    b.of_le (fun _ => min_le_left ..)
  have fields : Poly size (fun a => RSAHashWires.width (bytes (ks a)) (ks a) (order a.1 a.2)) := by
    change Poly size (fun a => (2*a.1.i.g+1)+((2*a.1.i.n+1)+((2*min a.1.i.B (SigmaOriginalRows.width a.1 a.2)+1)+
      ((2*RSAHashWires.width (bytes (ks a)) (ks a) (joined a.1 a.2)+1)+0))))
    exact (((MerkleBounds.const 2).mul g).add (MerkleBounds.const 1)).add
      ((((MerkleBounds.const 2).mul n).add (MerkleBounds.const 1)).add
       ((((MerkleBounds.const 2).mul takeP).add (MerkleBounds.const 1)).add
        ((((MerkleBounds.const 2).mul joinedP).add (MerkleBounds.const 1)).add (MerkleBounds.const 0))))
  exact GQCost.rt ks (fun a => order a.1 a.2) inputs fields
end Foundations.SigmaIndexedClock
