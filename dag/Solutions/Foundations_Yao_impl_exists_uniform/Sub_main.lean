import Definitions.Def_Foundations_Yao_EncodeClock

open SigabaNeo Foundations

theorem solution : ¬ (∃ C e : ℕ, ∀ (p : Garbling.Params) (k κ ι : ℕ),
      ∀ (g : Impl PRF.sig) (F : List Bool → List Bool → List Bool),
      Yao.PRFComputes (Yao.prfParams k κ ι) g F → PRF.WellFormed (Yao.prfParams k κ ι) g →
      ∃ impl : Impl Garbling.sig, Yao.Laws p ι κ F impl ∧ Garbling.cost impl ≤ C * (p.secBits + p.inputs + p.gates + p.outputs + k + κ + ι + 1) ^ e * PRF.cost g ^ e) := by
  intro hex
  let p : Garbling.Params := ⟨0, 0, 0, 0⟩
  obtain ⟨_, _, hh⟩ := hex
  have h := hh p 0 0 0
  obtain ⟨hc, hw⟩ := Yao.zeroPRF_spec 0 0 0
  obtain ⟨impl, hl, _⟩ := h _ _ hc hw
  exact Yao.not_laws_of_encode_clock _ _ _ _ impl hl
