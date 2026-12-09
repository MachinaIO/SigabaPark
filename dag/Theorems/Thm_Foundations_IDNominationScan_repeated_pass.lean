import Definitions.Def_Foundations_IDNominationScan

open SigabaNeo Cslib Foundations Foundations.IDNominationScan

/-- The first pass keeps the first slot with a framed accepting response. The second pass keeps the first matching chronological commitment/challenge pair. A framed index distinguishes index zero from an unsuccessful search. -/
theorem Foundations.IDNominationScan.repeated_pass (history : Bool) (N r : ℕ) (s : Cursor)
    (fit : ∀ j≤r,(word ((step history)^[j] s)).length≤N) :
    (pass history N r).run (word s)=PMF.pure (word ((step history)^[r] s)) := by
  sorry
