import Definitions.Def_Foundations_ThresholdGapPKEEmbedding

/-! Privacy of every admissible roster follows from the book's definition
quantified over exactly t−1 shares, including for malformed dealer tuples. -/
namespace Foundations.ThresholdGapSmallView
open SigabaNeo ThresholdGapPKEPort
open GenericThresholdDec (sp words)

def project (J K : Finset ℕ) (v : Option (List Word)) := v.map (fun xs =>
  (J.sort (·≤·)).map (fun j => xs.getD ((K.sort (·≤·)).idxOf j) []))

theorem project_law (p : SecretSharing.Params) (J K : Finset ℕ) (h : J⊆K) (w : Word) :
    project J K (SecretSharing.restrict p K w)=SecretSharing.restrict p J w := by
  unfold SecretSharing.restrict project
  cases e : decodeArgs p.n w with
  | none => rfl
  | some xs =>
    simp only [Option.map_some,Option.some.injEq]
    apply List.map_congr_left
    intro j hj
    have hK : j∈K.sort (·≤·) := by simpa using h (by simpa using hj)
    have ix := List.idxOf_lt_length_of_mem hK
    rw [List.getD_eq_getElem _ _ (by simpa using ix)]
    simp [List.getElem_idxOf]

theorem private_view (p : ThresholdDec.Params) (S : Impl SecretSharing.sig)
    (privateShares : SecretSharing.Secure (Z:=words) (sp p) S) (J : Finset (Fin p.n))
    (hj : J.card<p.t) (u v : Word) :
    SecretSharing.sharesAtLaw (Z:=words) (sp p) S u (ThresholdGapPKEEmbedding.ids p J)=
    SecretSharing.sharesAtLaw (Z:=words) (sp p) S v (ThresholdGapPKEEmbedding.ids p J) := by
  let U := ThresholdGapPKEEmbedding.ids p J
  have hU : U⊆Finset.Icc 1 p.n := by
    intro j h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_Icc.mpr ⟨by omega,i.isLt⟩
  have hc : U.card≤p.t-1 := (Finset.card_image_le).trans (by omega)
  obtain ⟨K,hUK,hK,hcard⟩ := Finset.exists_subsuperset_card_eq hU hc (by simp;have := p.t_le;omega)
  have eq := congrArg (PMF.map (project U K)) (privateShares u v K ⟨hK,hcard⟩)
  simpa only [SecretSharing.sharesAtLaw,PMF.map_comp,Function.comp_def,project_law _ _ _ hUK] using eq

end Foundations.ThresholdGapSmallView
