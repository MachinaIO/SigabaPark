import Definitions.Def_Foundations_MerkleLeafDriver
import Definitions.Def_Foundations_MerkleForgeryWire
import Definitions.Def_Foundations_NonceTerminalCost

/-! # Complete raw conversion from stateless to indexed Merkle forgeries
With a dyadic index alphabet, the reduction forwards each adaptive signing
query at a uniform random path and submits the recoded final forgery to the
same indexed experiment. The equality retains the indexed challenger's log. -/
namespace Foundations.MerkleIndexedReduction
open SigabaNeo Cslib Cslib.Probability.PMF TDFExchange SignatureExchangeDriver
open MerkleLeafDriver (adapter indexed)
noncomputable def output (A : Machine 1) := router (MerkleForgeryWire.route A.time).block
noncomputable def reducer (A : Machine 1) (w d R : ℕ) :=
  let V:=adapter A w d R
  let F:=output A
  NonceTerminalMachine.machine V (NonceTerminalRoutines.core V F).time R F

theorem execution {σ C : Type} (A : Machine 1) (w d R : ℕ) (pack : C → W)
    (host : W × List (Fin (2^w)) → StateT σ PMF C) (O : Fin 1 × W → StateT σ PMF W)
    (wire : ∀ m r s,r.length=d*w → O (0,encodeTuple [m,r]) s =
      (host (m,List.ofFn (MerkleLeafCoins.decode w d r)) s).map (fun z => (pack z.1,z.2)))
    (len : ∀ q s z,z∈(host q s).support → (pack z.1).length≤R)
    (rawLen : ∀ q s z,z∈(O (0,q) s).support → z.1.length≤R) (x : W) (u : σ) :
    (reducer A w d R).runWith O x u=(A.runWith (indexed w d pack host) x u).map
      (fun z => (MerkleForgeryWire.candidate A.time z.1,z.2)) := by
  rw [reducer,NonceTerminalMachine.run _ _ _ _ le_rfl _ rawLen,
    MerkleLeafDriver.execution _ _ _ _ _ _ _ wire len,←PMF.bind_pure_comp]
  apply bind_congr_on_support;intro z hz
  rw [output,MerkleForgeryWire.law _ _ (StreamCipher.length_output_le A _ x u z hz),PMF.pure_map]
  rfl

theorem cost (A : Machine 1) (w d R : ℕ) :
    let V:=adapter A w d R
    let F:=output A
    let D:=(NonceTerminalRoutines.core V F).time
    (reducer A w d R).cost≤CSM.RedJointCost.factorFor 2 1*(NonceTerminalCost.budget D R F)^20*
      ((F.time+29)*(2*(V.time+2)^2)*(MerkleLeafPorts.budget A.time (d*w) R*A.cost)) := by
  dsimp only;apply (NonceTerminalCost.cost ..).trans
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (MerkleLeafDriver.cost ..))
end Foundations.MerkleIndexedReduction
