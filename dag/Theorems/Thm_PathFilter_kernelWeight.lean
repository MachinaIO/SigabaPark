import Definitions.Def_PathFilter

theorem PathFilter.kernelWeight (es : List Bool) :
    Nat.card (PathFilter.Kernel es) * PathFilter.weight es ^ 2 = 2 ^ (es.length + 1) := by sorry
