import Definitions.Def_Foundations_IDHostSelect

open SigabaNeo Cslib Turing.MultiTapeTM Foundations Foundations.IDHostSelect

/-- Variable-width session lookup with an unrolled selector scan. -/
theorem solution (N r : ℕ) (m w : W) (hm : m.length≤N) (hw : w.length≤N) :
    (stage N r).M.run (encodeTuple [m,w])=PMF.pure (walk r m w) := by
  exact IDHostSelect.law N r m w hm hw
