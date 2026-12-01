import Definitions.Def_Foundations_ThresholdGSPrintedRelation
import Definitions.Def_Foundations_ThresholdGSROMTransfer

/-! # Corrected programmable share-proof client for Boneh–Shoup §22.3.6
The ciphertext relation is the one in §22.3.6.1. For the share prover and
combiner in §22.3.6.2 the common statement is (v,uᵢ,wᵢ). Both use the same
three-field serialization. Public hash queries and private proof submissions
of the complete adaptive CCA client pass through the two Attack Game 20.3
ports and retain the simulator's state across queries. -/
namespace Foundations.ThresholdGSProgrammedShares
open SigabaNeo Cslib ROM ThresholdElGamalFull ThresholdGSROMProofShares ROMProofQueryGame
open ThresholdGSROMCCA Cslib.Crypto.Protocols.SecretSharing ThresholdGSPrintedRelation
variable {q N : ℕ} [Fact q.Prime] {G : Type} [CommGroup G]

def statementWord (code : G ↪ Word) (v u w : G) := encodeTriple code (v,u,w)

noncomputable def combinerCheck (h : ROM.Params) (impl : ROMNIProof.Implementation)
    (pw : Word) (code : G ↪ Word) (v u w : G) (π : Word) :=
  impl.out1 h NIProof.Alg.verify pw [statementWord code v u w,π]

abbrev Ports (α : Type) := ProbOracleComp (fun _ : Fin 2 × Word => Word) α

def send (exp : ZMod q ↪ Word) (code : G ↪ Word) : PQuery q G → Ports Word
  | .inl w => ProbOracleComp.query (1,w)
  | .inr (k,u,v,w) => ProbOracleComp.query (0,encodeTuple [exp k,statementWord code v u w])

def serialize {α : Type} (exp : ZMod q ↪ Word) (code : G ↪ Word) (B : Client q G α) :=
  ProbOracleComp.simulate (send exp code) B

noncomputable def hashProofPort {σ : Type} (R : SigmaProtocol.Relation)
    (proof : Word → Word → StateT σ PMF Word) (hash : Word → StateT σ PMF Word)
    (z : Fin 2 × Word) := if z.1=0 then proofPort R proof z.2 else hash z.2

theorem single {σ : Type} (desc : Word) (exp : ZMod q ↪ Word) (code : G ↪ Word) (g v : G)
    (k : ZMod q) (proof : Word → Word → StateT σ PMF Word) (hash : Word → StateT σ PMF Word) :
    ProbOracleComp.runWith (hashProofPort (cipherRelation desc exp code g) proof hash)
      (send exp code (.inr (k,power g k,v,power v k))) =
      proof (exp k) (statementWord code v (power g k) (power v k)) := by
  funext s
  rw [send,ProbOracleComp.runWith_query]
  exact congrFun (swapped_valid desc exp code g v k proof) s

theorem vector {σ : Type} (desc : Word) (exp : ZMod q ↪ Word) (code : G ↪ Word) (g v : G)
    (sk : Fin N → ZMod q) (proof : Word → Word → StateT σ PMF Word) (hash : Word → StateT σ PMF Word) :
    ProbOracleComp.runWith (hashProofPort (cipherRelation desc exp code g) proof hash)
      (serialize exp code (calls g v sk)) =
      (List.finRange N).mapM (m:=StateT σ PMF) (fun i => do
        let w := power v (sk i)
        let π ← proof (exp (sk i)) (statementWord code v (power g (sk i)) w)
        pure (w,π)) := by
  unfold calls
  generalize List.finRange N = l
  induction l with
  | nil => rfl
  | cons i l ih =>
    funext s
    simp only [List.mapM_cons,serialize,ProbOracleComp.simulate_bind,ProbOracleComp.simulate_query,
      ProbOracleComp.simulate_pure,ProbOracleComp.runWith_bind,single,ProbOracleComp.runWith_pure] at ih ⊢
    simp only [PMF.pure_bind,PMF.bind_bind]
    rw [ih]
    simp only [bind_assoc,pure_bind]; rfl

noncomputable def client (exp : ZMod q ↪ Word) (code : G ↪ Word) (p : Shamir.Params (ZMod q) (Fin N))
    (L : Finset (Fin N)) (I : Suite G q) (g : G) (A : Adv q L G) (b : Bool) :=
  serialize exp code (proofClient p L I g A b)

noncomputable def simulated (desc : Word) (exp : ZMod q ↪ Word) (code : G ↪ Word) (g : G)
    (p : NIProof.Params) (sim : Simulator) {α : Type} (B : Ports α) :=
  let R := cipherRelation desc exp code g
  let pw := NIProof.paramsWord R p
  ProbOracleComp.runWith (hashProofPort R (fun _ y => Simulator.step sim.proof pw y)
    (Simulator.step sim.oracle pw)) B sim.initial

noncomputable def real (desc : Word) (exp : ZMod q ↪ Word) (code : G ↪ Word) (g : G)
    (h : ROM.Params) (p : NIProof.Params) (I : ROMNIProof.Implementation) {α : Type} (B : Ports α) :=
  let R := cipherRelation desc exp code g
  let pw := NIProof.paramsWord R p
  ProbOracleComp.runWith (hashProofPort R (fun w y => I.out1 h NIProof.Alg.prove pw [w,y])
    (ROM.hash h true)) B ROM.empty

theorem machine_games (desc : Word) (exp : ZMod q ↪ Word) (code : G ↪ Word) (g : G)
    (h : ROM.Params) (p : NIProof.Params) (I : ROMNIProof.Implementation) (sim : Simulator) (B : Machine 2) :
    let R := cipherRelation desc exp code g
    let prog := B.machine.runOracle B.time (NIProof.paramsWord R p)
    real desc exp code g h p I prog = ROMProofQueryGame.real h R p I B ∧
    simulated desc exp code g p sim prog = ROMProofQueryGame.simulated R p sim B := ⟨rfl,rfl⟩

end Foundations.ThresholdGSProgrammedShares
