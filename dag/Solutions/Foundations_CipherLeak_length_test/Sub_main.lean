import Definitions.Def_Foundations_CipherLeak

open Foundations SigabaNeo SigabaNeo.Tape CipherLeak Cslib.Crypto.Protocols.PerfectSecrecy

theorem solution (n : ℕ) (hn : 0 < n) :
    ¬ (variableLengthOTP n).PerfectlySecret ∧
    (emptyTest n).cost = emptyClock n +
      6 * (emptyP.size + 4) * 3^3 * 3^0 * Machine.entryBits 3 (emptyP.size + 4) 0 ∧
    ∀ (m c : {w : List Bool // w.length ≤ n}),
      c ∈ ((variableLengthOTP n).ciphertextDist m).support →
      (emptyTest n).run c.val = PMF.pure [decide (m.val = [])] := by
  refine ⟨not_perfectlySecret_variableLengthOTP hn, Kit.cost_machineC .., ?_⟩
  intro m c hc
  have hl : c.val.length = m.val.length := by
    by_contra h
    exact hc (variableLengthOTP_ciphertextDist_apply_of_length_ne h)
  rw [empty_run n c.val c.property]
  by_cases hm : m.val = []
  · have h : c.val = [] := List.length_eq_zero_iff.mp (by simpa [hm] using hl)
    simp [h,hm]
  · have h : c.val ≠ [] := fun he => hm (List.length_eq_zero_iff.mp (by simpa [he] using hl.symm))
    simp [hm,h]
