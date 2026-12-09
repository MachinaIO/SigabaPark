import Definitions.Def_Foundations_EncodedPRFPadTape

open Foundations Foundations.EncodedPRF Foundations.EncodedPRFPadTape SigabaNeo

theorem solution (n L : ℕ) (hn : 0 < n) :
    (machine n L).cost ≤ (GGMHM.KM + 6 * 3^42 * 65 * 241) *
      (n*L + (n*L+1)*(n+5) + 3)^2 ∧
    ∀ w : Relay.WordLe (n*L), (machine n L).run w.val =
      PMF.pure (flatten (padded (L := L) hn w)) := by
  refine ⟨padding_cost n L,?_⟩
  intro w
  rw [padding_law n L hn w.val w.property]
  change PMF.pure (pad n w.val) = PMF.pure (PRF.funWord (PRF.wordFun (n*(w.val.length/n+1)) (pad n w.val)))
  rw [← pad_len hn w.val, PRF.funWord_wordFun]
