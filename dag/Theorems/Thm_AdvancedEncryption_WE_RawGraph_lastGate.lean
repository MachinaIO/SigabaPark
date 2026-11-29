import Definitions.Def_SerpentineRawRoles
open SigabaNeo SerpentinePrimary
theorem AdvancedEncryption.WE.RawGraph.lastGate (gs : GateList) (w : List Bool) (a b : Nat) (ha : a≤w.length) (hb : b≤w.length) :
    evalGates (w,gs++[(a,b)]) = !((true::w).getD a true && (true::w).getD b true) := by sorry
