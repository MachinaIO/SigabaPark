import Definitions.Def_Foundations_EncryptedCircuitMachines

namespace Foundations.EncryptedCircuitMachines
open SigabaNeo LinearSigma LinearSigma.Generic SigmaCircuit

theorem _root_.solution : ∃ C d : ℕ, ∀ {q n m t : ℕ} [Fact q.Prime] {G V Y : Type}
    [AddCommGroup G] [Module (ZMod q) G] [AddCommGroup V] [Module (ZMod q) V]
    [Nonempty Y] (g : G) (F : Y → Formula q n m G V) (xw vw yw desc)
    (p : SigmaProtocol.Params) (K : Arithmetic (model g F xw vw yw desc) t p),
    2^p.chalLen ≤ q → (n+m)*q*2^p.secBits ≤ 2^t →
    let R := (model g F xw vw yw desc).rel
    SigmaProtocol.cost (implementation K) ≤ C*(inputSize K+1)^d ∧
    SigmaProtocol.Correct R p (implementation K) ∧ SigmaProtocol.SpecialSound R p (implementation K) ∧
    SigmaProtocol.SpecialSHVZK R p (implementation K) := by
  exact uniform

end Foundations.EncryptedCircuitMachines
