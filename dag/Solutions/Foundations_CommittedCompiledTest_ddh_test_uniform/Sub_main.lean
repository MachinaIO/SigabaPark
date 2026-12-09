import Definitions.Def_Foundations_CommittedCompiledCost

namespace Foundations.CommittedCompiledTest
open SigabaNeo MerkleBounds
open CommittedCircuit

theorem _root_.solution : ∃ K d : ℕ, ∀ {q n m t : ℕ} [Fact q.Prime] {G V C S : Type} [Fintype G] [AddCommGroup G]
    [Module (ZMod q) G] [AddCommGroup V] [Module (ZMod q) V] [DecidableEq G] [DecidableEq V]
    {g : G} {ι : C ↪ ZMod q} {μ : PMF (First q n m V C S)} {D : S → Transcript q n m G V → PMF Bool}
    (P : Ports g ι μ D t) (i : Fin m), (ConversationNativeBound.tester (components P) i).cost ≤
    K*(P.cap+P.width+m+n+t+P.realArithmetic.cost+P.dummyArithmetic.cost+P.first.cost+
      (P.arithmetic i).cost+P.terminal.cost+1)^d := by
  exact uniform

end Foundations.CommittedCompiledTest
