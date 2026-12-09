import Definitions.Def_Foundations_IDChronologicalNomination

open SigabaNeo Cslib Foundations Foundations.IDChronologicalNomination Foundations.IDHostCircuit

/-- The scanner first selects a winning slot in bank order, then identifies the first matching challenge in arrival order. Both passes re-enter a single transition machine and are bounded for arbitrary serialized inputs. -/
theorem Foundations.IDChronologicalNomination.compiled_nomination (i : IDRequestRoute.Arg) (w : W) (hw : w.length≤ i.N) :
    (nominate.gate i).M.run w=PMF.pure (value w i.r) := by
  sorry
