import Definitions.Def_Foundations_FDHCompiledCache
import Definitions.Def_Foundations_FDHRuntimeCost

/-! # Uniform total description and running-time cost of the FDH local handler -/
namespace Foundations.FDHCompiledCache
open SigabaNeo Cslib ROM FDHRuntimePhaseLaw FDHCacheCapacity FDHRuntimeLookup
open MerkleBounds ROMKDF GGMHM Cascade.RedLookup
def width (a : Args) := a.B+a.N+a.h.maxInput+a.h.outLen+(TDF.paramsWord a.tp).length+a.M.cost
abbrev Cost := Poly width
local macro "polys" : tactic => `(tactic| repeat' first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.mul | with_reducible apply Poly.add | with_reducible apply Poly.pow)
private theorem b : Cost Args.B := linear (by intro a;dsimp [width];omega)
private theorem n : Cost Args.N := linear (by intro a;dsimp [width];omega)
private theorem hi : Cost (fun a => a.h.maxInput) := linear (by intro a;dsimp [width];omega)
private theorem ho : Cost (fun a => a.h.outLen) := linear (by intro a;dsimp [width];omega)
private theorem tp : Cost (fun a => (TDF.paramsWord a.tp).length) := linear (by intro a;dsimp [width];omega)
private theorem m : Cost (fun a => a.M.cost) := linear (by intro a;dsimp [width];omega)
private theorem lookupCost : Cost (fun a => (lookup a).cost) := by
  have b' := b
  have n' := n
  have i' := hi
  have o' := ho
  have R : Cost (fun a => (InputTape.machine a.B a.h.outLen).cost) := by
    apply Poly.of_le _ (fun a : Args => InputTape.cost a.B a.h.outLen)
    polys
  have rt := R.of_le (fun a => (InputTape.machine a.B a.h.outLen).time_le_cost)
  obtain ⟨C,e,h⟩ := FDHRuntimeLookup.prep.cost
  have F := ((const C).mul ((rt.add (const 1)).pow e)).of_le
    (fun a => h (InputTape.machine a.B a.h.outLen).time)
  let span := fun a : Args => (FDHRuntimeLookup.prep.gate (InputTape.machine a.B a.h.outLen).time).bound
  have l : Cost (fun a => (lookupM (CacheEncoding.entryCap a.h) a.N (span a)).cost) := by
    apply Poly.of_le _ (fun a : Args => cost_lookupM (CacheEncoding.entryCap a.h) a.N (span a))
    unfold CacheEncoding.entryCap
    polys
  have carried := (((const 4).mul F).add (const 15921400)).mul l
  have sub := carried.of_le (fun a => Carry.cost_onFirst_le _ (span a))
  apply GenericThresholdSig.KeyGenTape.seqCost _ sub
  exact GenericThresholdSig.KeyGenTape.seqCost R (F.of_le (fun a => (FDHRuntimeLookup.prep.gate _).cost))
private theorem imageCost : Cost (fun a => (image a).cost) := by
  obtain ⟨C,e,h⟩ := FDHCacheEvaluation.uniform
  exact ((const C).mul ((((tp.add (lookupCost.of_le (fun a => (lookup a).time_le_cost))).add m).add (const 1)).pow e)).of_le
    (fun a => h _ _ _)
private theorem lensSize (a : Args) :
    (BonehBoyen.DomainPorts.list (lens a.h a.p a.pub)).length≤a.h.maxInput+1 ∧
    (BonehBoyen.DomainPorts.list (lens a.h a.p a.pub)).sum≤(a.h.maxInput+1)*a.h.maxInput := by
  let L := BonehBoyen.DomainPorts.list (lens a.h a.p a.pub)
  have sub : lens a.h a.p a.pub ⊆ Finset.range (a.h.maxInput+1) := by
    cases a.pub <;> simp [lens]
  have sz : L.length≤a.h.maxInput+1 := by
    simpa [L,BonehBoyen.DomainPorts.list] using Finset.card_le_card sub
  have elem : ∀ x∈L,x≤a.h.maxInput := by
    intro x hx
    exact Nat.le_of_lt_succ (Finset.mem_range.mp (sub (by simpa [L,BonehBoyen.DomainPorts.list] using hx)))
  have total (xs : List ℕ) (bound : ∀ x∈xs,x≤a.h.maxInput) : xs.sum≤xs.length*a.h.maxInput := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      have hx := bound x (by simp)
      have tail := ih (fun z hz => bound z (by simp [hz]))
      simp only [List.sum_cons,List.length_cons,Nat.succ_mul];omega
  exact ⟨sz,(total L elem).trans (Nat.mul_le_mul_right _ sz)⟩

theorem uniform : ∃ K d : ℕ,∀ a,(machine a).cost≤K*(width a+1)^d := by
  change Cost _
  obtain ⟨C,e,h⟩ := FDHCacheRequest.uniform
  have it := imageCost.of_le (fun a => (image a).time_le_cost)
  have iw := hi.add (const 1)
  have sz := iw.of_le (fun a => (lensSize a).1)
  have sm := (iw.mul hi).of_le (fun a => (lensSize a).2)
  have rr : Cost (fun a => (route a).cost) := ((const C).mul ((((it.add sm).add sz).add (const 1)).pow e)).of_le
    (fun a => h (req a))
  obtain ⟨D,k,l⟩ := FDHRuntimePhase.uniform
  have fin := ((const D).mul (((rr.of_le (fun a => (route a).time_le_cost)).add (const 1)).pow k)).of_le (fun a => l (route a).time)
  exact GenericThresholdSig.KeyGenTape.seqCost
    (GenericThresholdSig.KeyGenTape.seqCost (GenericThresholdSig.KeyGenTape.seqCost lookupCost imageCost) rr) fin
end Foundations.FDHCompiledCache
