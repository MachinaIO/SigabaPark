import Definitions.Def_Foundations_ElGamalBitCost

namespace Foundations.ElGamalBitChecks
open SigabaNeo MerkleBounds ElGamalBitMachines

theorem _root_.solution : ∃ K d : ℕ, ∀ {q t : ℕ} [Fact q.Prime] {G : Type} [Fintype G] [AddCommGroup G]
    [Module (ZMod q) G] [DecidableEq G] {g : G} (P : Arithmetic (q:=q) g t) (E : Ops (q:=q) g),
    (proposer P).cost+(ElGamalBitMachines.simulator P).cost+P.responseEval.cost+(verifier E).cost+(extractor E).cost ≤
      K*(t+P.cap+E.cap+P.commitEval.cost+P.simEval.cost+P.responseEval.cost+E.project.cost+
        E.verify.cost+E.pick.cost+E.divide.cost+1)^d := by
  exact uniform_five

end Foundations.ElGamalBitChecks
