import Definitions.Def_Foundations_ThresholdGapGames
import Definitions.Def_Foundations_Impl_GenericThresholdSig_ForgeryExtraction

/-! Game 22.9 for the generic multisignature construction. The threshold
forgery's own signer list identifies a fresh ordinary signature on the
target message, even after arbitrary queries to different subsets on other
messages. The probability bound charges each possible victim once. -/
namespace Foundations.ThresholdGapFresh
open SigabaNeo Threshold
open GenericThresholdSig (Word valid ok)
open GenericThresholdSig.SecurityTrace

variable (p : ThresholdSig.Params) (b : Signature.Params) (S : Impl Signature.sig) (B : ℕ)
def fresh (pk m w : Word) (s : ThresholdGapGames.State) (j : ℕ) := j ∉ s.corrupt ∧ j ∉ s.used m ∧
  ∃ v, extract p.n p.t B j w=some v ∧ ok b S (share p.n pk j) m v

theorem witness (pk m w : Word) (s : ThresholdGapGames.State) (budget : (s.corrupt ∪ s.used m).card<p.t)
    (good : valid b S p.n p.t B pk m w) : ∃ j ∈ Finset.Icc 1 p.n,fresh p b S B pk m w s j := by
  let U := Finset.Icc 1 p.n
  let L := (s.corrupt ∪ s.used m) ∩ U
  have hL : L.card ≤ p.t-1 := by
    have h := Finset.card_le_card (Finset.inter_subset_left (s₁:=s.corrupt ∪ s.used m) (s₂:=U))
    change L.card ≤ _ at h
    omega
  have hU : p.t-1 ≤ U.card := by simp [U];have := p.t_le;omega
  obtain ⟨L',h1,h2,h3⟩ := Finset.exists_subsuperset_card_eq (Finset.inter_subset_right (s₁:=s.corrupt ∪ s.used m) (s₂:=U)) hL hU
  obtain ⟨j,hj,hn,v,he,hv⟩ := honest_extract p b S B pk m w L' ⟨h2,h3⟩ good
  have hf : j ∉ s.corrupt ∪ s.used m := fun h => hn (h1 (Finset.mem_inter.mpr ⟨h,hj⟩))
  exact ⟨j,hj,fun h => hf (Finset.mem_union_left _ h),fun h => hf (Finset.mem_union_right _ h),v,he,hv⟩

theorem bound {α : Type} (μ : PMF α) (pk m w : α → Word) (s : α → ThresholdGapGames.State) :
    μ.toOuterMeasure {a | ((s a).corrupt ∪ (s a).used (m a)).card<p.t ∧ valid b S p.n p.t B (pk a) (m a) (w a)} ≤
      ∑ j ∈ Finset.Icc 1 p.n, μ.toOuterMeasure {a | fresh p b S B (pk a) (m a) (w a) (s a) j} := by
  let A (j : ℕ) := {a | fresh p b S B (pk a) (m a) (w a) (s a) j}
  apply le_trans (b:=μ.toOuterMeasure (⋃ j ∈ Finset.Icc 1 p.n, A j))
  · apply μ.toOuterMeasure.mono
    intro a ha
    obtain ⟨j,hj,h⟩ := witness p b S B _ _ _ _ ha.1 ha.2
    exact Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨hj,h⟩⟩
  · exact MeasureTheory.measure_biUnion_finset_le _ _

end Foundations.ThresholdGapFresh
