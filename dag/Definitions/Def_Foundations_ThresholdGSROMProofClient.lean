import Definitions.Def_Foundations_ThresholdGSROMCCALaw

/-! # Adaptive proof-query distinguisher for threshold GS
The client generates the entire sharing itself. Its proof port receives the
witness and DH tuple of each share released by the decryption challenger. All
other protocol code, including the encryption proof, uses the public hash port.
The client retains the associated-data blacklist across adaptive calls. -/
namespace Foundations.ThresholdGSROMCCA
open SigabaNeo Cslib Cslib.Crypto.Protocols.SecretSharing ThresholdElGamalFull ROM
variable {q N : ℕ} [Fact q.Prime] {G : Type} [CommGroup G]

abbrev PQuery (q : ℕ) (G : Type) := Sum Word (ZMod q × (G × G × G))
abbrev Client (q : ℕ) (G α : Type) := ProbOracleComp (fun _ : PQuery q G => Word) α

def publicCall {α : Type} (x : Hash α) : Client q G α :=
  ProbOracleComp.simulate (fun w => ProbOracleComp.query (.inl w : PQuery q G)) x

def calls (g v : G) (sk : Fin N → ZMod q) : Client q G (Reports G) :=
  (List.finRange N).mapM fun i => do
    let u := power g (sk i)
    let w := power v (sk i)
    let proof ← ProbOracleComp.query (.inr (sk i,(u,v,w)) : PQuery q G)
    pure (w,proof)

noncomputable def clientPort (I : Suite G q) (g pk : G) (bit : Bool) (sk : Fin N → ZMod q)
    (z : Query G) : StateT (Finset Word) (Client q G) (Repl G (Reports G) z) :=
  match z with
  | .inl w => fun s => do
    let u ← ProbOracleComp.query (.inl w : PQuery q G)
    pure (u,s)
  | .inr (.inl (m,m',d)) => fun s => do
    if m.length=m'.length then
      let ct ← publicCall (enc I g pk (if bit then m' else m) d)
      pure (some ct,insert d s)
    else pure (none,s)
  | .inr (.inr (ct,d)) => fun s => do
    if d∈s then pure ([],s) else
      let ok ← publicCall (checkCT I ct d)
      if ok then
        let shares ← calls g ct.1 sk
        pure (shares,s)
      else pure ([],s)

noncomputable def play {α : Type} (I : Suite G q) (g pk : G) (bit : Bool) (sk : Fin N → ZMod q)
    (A : ProbOracleComp (Repl G (Reports G)) α) (s : Finset Word) : Client q G (α × Finset Word) :=
  OracleComp.interpret (OracleComp.sumHandler
    (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n) : Client q G _))
    (clientPort I g pk bit sk)) A s

noncomputable def proofClient (p : Shamir.Params (ZMod q) (Fin N)) (L : Finset (Fin N))
    (I : Suite G q) (g : G) (A : Adv q L G) (bit : Bool) : Client q G (Bool × Finset Word) := do
  let a ← ProbOracleComp.sample (ProbComp.uniform (ZMod q))
  let r ← ProbOracleComp.sample (ProbComp.uniform (Shamir.Randomness p))
  let sk := Shamir.share p r a
  play I g (power g a) bit sk (A (power g a) (fun i => power g (sk i)) (fun j => sk j)) ∅

def install (prover : ZMod q → G × G × G → Hash Word) (z : PQuery q G) : Hash Word :=
  match z with
  | .inl w => ProbOracleComp.query w
  | .inr (w,y) => prover w y

def wire {α : Type} (prover : ZMod q → G × G × G → Hash Word) (B : Client q G α) : Hash α :=
  ProbOracleComp.simulate (install prover) B

theorem wire_public {α : Type} (pr : ZMod q → G × G × G → Hash Word) (x : Hash α) :
    wire pr (publicCall x) = x := by
  induction x using ProbOracleComp.induction with
  | pure a => rfl
  | sample_bind n k ih =>
    simp only [wire,publicCall,ProbOracleComp.simulate_bind,ProbOracleComp.simulate_sample] at ih ⊢
    exact congrArg _ (funext ih)
  | query_bind w k ih =>
    simp only [wire,publicCall,ProbOracleComp.simulate_bind,ProbOracleComp.simulate_query] at ih ⊢
    exact congrArg _ (funext ih)

end Foundations.ThresholdGSROMCCA
