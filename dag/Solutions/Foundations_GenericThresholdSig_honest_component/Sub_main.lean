import Definitions.Def_Foundations_Impl_GenericThresholdSig

open SigabaNeo Foundations Threshold GenericThresholdSig

theorem solution (p : ThresholdSig.Params) (base : Signature.Params) (S : Impl Signature.sig)
    (bound : ℕ) (pk m w : Word) (L : Finset ℕ) (hL : IsIndexSet p.n (p.t-1) L)
    (hw : valid base S p.n p.t bound pk m w) :
    ∃ J ws, w = signature J ws ∧ ∃ j v, j ∈ J ∧ j ∉ L ∧
      (j,v) ∈ (J.sort (· ≤ ·)).zip ws ∧ ok base S (share p.n pk j) m v := by
  classical
  obtain ⟨J, ws, hJ, hwlen, _, he, hb⟩ := hw
  have hns : ¬ J ⊆ L := by
    intro hs
    have hle := Finset.card_le_card hs
    rw [hJ.2, hL.2] at hle
    have := p.t_pos
    omega
  obtain ⟨j,hj,hon⟩ := Finset.not_subset.mp hns
  let js := J.sort (· ≤ ·)
  have hjs : j ∈ js := by simpa [js] using hj
  obtain ⟨k,hk,helem⟩ := List.getElem_of_mem hjs
  have hlen : js.length = ws.length := by simp [js, hJ.2, hwlen]
  have hkw : k < ws.length := by omega
  have hz : (j,ws[k]) ∈ js.zip ws := by
    have hkz : k < (js.zip ws).length := by simp [hlen,hkw]
    rw [← helem, ← List.getElem_zip (h := hkz)]
    exact List.getElem_mem hkz
  refine ⟨J, ws, he, j, ws[k], hj, hon, hz, ?_⟩
  by_contra hn
  have hin : j ∈ bad base S p.n pk m J ws := by
    unfold bad
    exact Finset.mem_image.mpr ⟨(j,ws[k]), List.mem_toFinset.mpr
      (List.mem_filter.mpr ⟨hz,decide_eq_true hn⟩),rfl⟩
  simp [hb] at hin
