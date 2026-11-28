import Definitions.Def_PathFilter

theorem PathFilter.totalRecurrence (n : Nat) :
    PathFilter.sumMasks (n + 2) PathFilter.weight =
      PathFilter.sumMasks (n + 1) PathFilter.weight + 4 * PathFilter.sumMasks n PathFilter.weight := by sorry
