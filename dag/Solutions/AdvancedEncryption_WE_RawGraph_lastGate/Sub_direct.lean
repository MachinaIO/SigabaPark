import Definitions.Def_SerpentineRawRoles
open SigabaNeo SerpentinePrimary
theorem solution (gs : GateList) (w : List Bool) (a b : Nat) (ha : a≤w.length) (hb : b≤w.length) :
    evalGates (w,gs++[(a,b)]) = !((true::w).getD a true && (true::w).getD b true) := by
  obtain ⟨t,h⟩:=preserved gs (true::w) true
  simp only [evalGates,List.foldl_append,List.foldl_cons,List.foldl_nil,estep,h]
  have H (i : Nat) (hi : i≤w.length) :
      ((true::w)++t).getD i true=(true::w).getD i true := by
    simp only [List.getD_eq_getElem?_getD,List.getElem?_append,show i<(true::w).length by simpa using hi,ite_true]
  rw [H a ha,H b hb]
