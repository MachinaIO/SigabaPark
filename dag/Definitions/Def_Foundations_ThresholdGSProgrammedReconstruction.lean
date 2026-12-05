import Definitions.Def_Foundations_ThresholdGSProgrammedShares

/-! # Reconstructing threshold GS reports against a stateful proof simulator

On an accepted ciphertext the strong decryption answer is v^a. Along with the
corrupted shares and the public key this determines every share statement.
Direct public queries and simulator proofs below act on the same state.
The experiment starts after ciphertext validation and blacklist checking. -/
namespace Foundations.ThresholdGSProgrammedReconstruction
open SigabaNeo Cslib ROM ThresholdElGamalFull ThresholdGSProgrammedShares
open ThresholdGSROMCCA ROMProofQueryGame Cslib.Crypto.Protocols.SecretSharing
variable {q N : ℕ} [Fact q.Prime] {G : Type} [CommGroup G]

noncomputable def answers {S : Type} (code : G ↪ Word) (issue : Word → StateT S PMF Word)
    (v : G) (u w : Fin N → G) :=
  (List.finRange N).mapM (m:=StateT S PMF) fun i => do
    let π ← issue (statementWord code v (u i) (w i))
    pure (w i,π)

noncomputable def reconstruct {S : Type} (p : Shamir.Params (ZMod q) (Fin N)) (L : Finset (Fin N))
    (code : G ↪ Word) (issue : Word → StateT S PMF Word) (g pk v strong : G) (c : L → ZMod q) :=
  answers code issue v (publicShares p L g pk c) (publicShares p L v strong c)

theorem corrected_vector {S : Type} (p : Shamir.Params (ZMod q) (Fin N)) (L : Finset (Fin N))
    (hL : L.card=p.threshold) (desc : Word) (exp : ZMod q ↪ Word) (code : G ↪ Word)
    (g v : G) (hg : g^q=1) (hv : v^q=1) (a : ZMod q) (r : Shamir.Randomness p)
    (issue hash : Word → StateT S PMF Word) :
    reconstruct p L code issue g (power g a) v (power v a) (fun j => Shamir.share p r a j) =
    ProbOracleComp.runWith (hashProofPort (ThresholdGSPrintedRelation.cipherRelation desc exp code g)
      (fun _ => issue) hash) (serialize exp code (calls g v (Shamir.share p r a))) := by
  rw [vector, reconstruct,funext (publicShares_real p L hL g hg a r),
    funext (publicShares_real p L hL v hv a r)]
  rfl

/-- Port zero takes a validated decryption request. Port one serves public hash queries. -/
noncomputable def port {S : Type} (code : G ↪ Word) (readV : Word → Option G)
    (hash : Word → StateT S PMF Word) (shares : G → StateT S PMF (Reports G))
    (z : Fin 2 × Word) : StateT S PMF Word := do
  if z.1=0 then
    match readV z.2 with
    | none => pure []
    | some v =>
      let xs ← shares v
      pure (encodeTuple (xs.map fun x => encodeTuple [code x.1,x.2]))
  else hash z.2

theorem adaptive (p : Shamir.Params (ZMod q) (Fin N)) (L : Finset (Fin N))
    (hL : L.card=p.threshold) (desc : Word) (exp : ZMod q ↪ Word) (code : G ↪ Word)
    (g : G) (order : ∀ v : G,v^q=1) (a : ZMod q) (r : Shamir.Randomness p)
    (readV : Word → Option G) (sim : Simulator) (pw : Word) (M : Machine 2) (input st : Word) :
    let issue := Simulator.step sim.proof pw
    let hash := Simulator.step sim.oracle pw
    M.runWith (port code readV hash (fun v => reconstruct p L code issue g (power g a) v
      (power v a) (fun j => Shamir.share p r a j))) input st =
    M.runWith (port code readV hash (fun v => ProbOracleComp.runWith
      (hashProofPort (ThresholdGSPrintedRelation.cipherRelation desc exp code g) (fun _ => issue) hash)
      (serialize exp code (calls g v (Shamir.share p r a))))) input st := by
  intro issue hash
  rw [funext (fun v => corrected_vector p L hL desc exp code g v (order g) (order v) a r issue hash)]

end Foundations.ThresholdGSProgrammedReconstruction
