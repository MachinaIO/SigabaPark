import Definitions.Def_Foundations_RainbowTableInversionLowerBound

open Foundations RainbowTableInversionLowerBound

theorem solution
    (n rows chain Q : ℕ) (offline : Ask (Fin (2^n)))
    (keep : Trace (Fin (2^n)) → Table) (online : Table → Fin (2^n) → Ask (Fin (2^n)))
    (guess : Table → Fin (2^n) → Trace (Fin (2^n)) → Fin (2^n)) (y : Fin (2^n))
    (layout : ∀ f : Equiv.Perm (Fin (2^n)),let tab := keep (record offline f (rows*chain))
      tab.length=rows ∧ ∀ r ∈ tab, r.1.length=n ∧ r.2.length=n)
    (correct : ∀ f : Equiv.Perm (Fin (2^n)),let tab := keep (record offline f (rows*chain))
      f (guess tab y (record (online tab y) f Q))=y) :
    2^n-(rows*chain+1)≤Q ∧ ∀ f : Equiv.Perm (Fin (2^n)),
      (RainbowTable.serialize (keep (record offline f (rows*chain)))).length=rows*(2*n) := by
  exact RainbowTableInversionLowerBound.table_budget n rows chain Q offline keep online guess y layout correct
