import Definitions.Def_Foundations_ThresholdGSROMProofShares
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith

/-! # Threshold GS in a fixed public-oracle environment (Theorem 22.9)
The AD-only challenger answers LR encryption, full-vector decryption and public hash
queries. Encryption and verification are programs over the same hash as the client;
the ciphertext includes its own proof. In the share-proof hybrid, a public simulator
can generate a proof from the statement using this hash. The strong-CCA client samples
a zero sharing and interpolates the public key and each accepted decryption response.
The strong-CCA port enforces the blacklist and validates the actual ciphertext. -/
namespace Foundations.ThresholdGSROMCCA
open SigabaNeo Cslib Cslib.Crypto.Protocols.SecretSharing ThresholdElGamalFull ROM
variable {q N : ℕ} [Fact q.Prime] {G : Type} [CommGroup G]
abbrev Hash (α : Type) := ProbOracleComp (fun _ : Word => Word) α
abbrev CT (G : Type) := G × Word × G × Word
abbrev Query (G : Type) := Sum Word (Sum (Word × Word × Word) (CT G × Word))
def Repl (G R : Type) : Query G → Type
  | .inl _ => Word
  | .inr (.inl _) => Option (CT G)
  | .inr (.inr _) => R

structure Suite (G : Type) (q : ℕ) where
  derive : G → G → Hash Word
  encrypt : Word → Word → ProbComp Word
  tag : G → Word → Hash G
  prove : ZMod q → G × G × G → Hash Word
  verify : G × G × G → Word → Hash Bool

noncomputable def enc (I : Suite G q) (g pk : G) (m d : Word) : Hash (CT G) := do
  let r ← ProbOracleComp.sample (ProbComp.uniform (ZMod q))
  let v := power g r
  let k ← I.derive v (power pk r)
  let e ← ProbOracleComp.sample (I.encrypt k m)
  let u ← I.tag v d
  let w := power u r
  let π ← I.prove r (u,v,w)
  pure (v,e,w,π)

def checkCT (I : Suite G q) (ct : CT G) (d : Word) : Hash Bool := do
  let u ← I.tag ct.1 d
  I.verify (u,ct.1,ct.2.2.1) ct.2.2.2

noncomputable def evalH {α : Type} (H : Word → Word) (x : Hash α) :=
  OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle (fun w => PMF.pure (H w))) x

noncomputable def host {R : Type} (I : Suite G q) (H : Word → Word) (g pk : G)
    (b : Bool) (reject : R) (reply : G → Hash R) :
    (z : Query G) → StateT (Finset Word) PMF (Repl G R z)
  | .inl w, s => PMF.pure (H w,s)
  | .inr (.inl (m,m',d)), s =>
    if m.length=m'.length then (evalH H (enc I g pk (if b then m' else m) d)).map
      (fun ct => (some ct,insert d s)) else PMF.pure (none,s)
  | .inr (.inr (ct,d)), s =>
    if d∈s then PMF.pure (reject,s) else
      (evalH H (checkCT I ct d)).bind fun ok =>
        if ok then (evalH H (reply ct.1)).map (·,s) else PMF.pure (reject,s)

abbrev Reports (G : Type) := List (G × Word)
def proofs (sim : G × G × G → Hash Word) (v : G) (commit share : Fin N → G) : Hash (Reports G) :=
  (List.finRange N).mapM fun i => do
    let π ← sim (commit i,v,share i)
    pure (share i,π)

def liftHash {α R : Type} (x : Hash α) : ProbOracleComp (Repl G R) α :=
  ProbOracleComp.simulate (fun w => ProbOracleComp.query (spec:=Repl G R) (.inl w)) x

theorem run_lift {α R : Type} (I : Suite G q) (H : Word → Word) (g pk : G) (b : Bool)
    (reject : R) (reply : G → Hash R) (x : Hash α) (s : Finset Word) :
    ProbOracleComp.runWith (host I H g pk b reject reply) (liftHash x) s = (evalH H x).map (·,s) := by
  let O := host I H g pk b reject reply
  let f := fun w : Word => ProbOracleComp.query (spec:=Repl G R) (.inl w)
  change ProbOracleComp.runWith O (ProbOracleComp.simulate f x) s = _
  rw [ProbOracleComp.runWith_simulate O f x s]
  dsimp only [O,f]
  have eq : (fun w : Word => ProbOracleComp.runWith (host I H g pk b reject reply)
      (ProbOracleComp.query (spec:=Repl G R) (.inl w))) =
      fun w => (StateT.lift (PMF.pure (H w)) : StateT (Finset Word) PMF Word) := by
    funext w st
    rw [ProbOracleComp.runWith_query]
    change PMF.pure (H w,st) = (PMF.pure (H w)).bind _
    rw [PMF.pure_bind]; rfl
  rw [eq]
  exact ProbOracleComp.runWith_lift (fun w : Word => PMF.pure (H w)) x s

noncomputable def translate (p : Shamir.Params (ZMod q) (Fin N)) (L : Finset (Fin N)) (g pk : G)
    (w : L → ZMod q) (sim : G × G × G → Hash Word) (z : Query G) :
    ProbOracleComp (Repl G (Option G)) (Repl G (Reports G) z) :=
  match z with
  | .inl x => ProbOracleComp.query (spec:=Repl G (Option G)) (.inl x)
  | .inr (.inl x) => ProbOracleComp.query (spec:=Repl G (Option G)) (.inr (.inl x))
  | .inr (.inr (ct,d)) => do
    let strong ← ProbOracleComp.query (spec:=Repl G (Option G)) (.inr (.inr (ct,d)))
    match strong with
    | none => pure []
    | some u => liftHash (proofs sim ct.1 (publicShares p L g pk w) (publicShares p L ct.1 u w))

abbrev Adv (q : ℕ) (L : Finset (Fin N)) (G : Type) := G → (Fin N → G) → (L → ZMod q) →
  ProbOracleComp (Repl G (Reports G)) Bool

noncomputable def reducer (p : Shamir.Params (ZMod q) (Fin N)) (L : Finset (Fin N)) (g : G)
    (sim : G × G × G → Hash Word) (A : Adv q L G) (pk : G) : ProbOracleComp (Repl G (Option G)) Bool := do
  let r ← ProbOracleComp.sample (ProbComp.uniform (Shamir.Randomness p))
  let w := fun j : L => Shamir.share p r 0 j
  ProbOracleComp.simulate (translate p L g pk w sim) (A pk (publicShares p L g pk w) w)

noncomputable def strong (I : Suite G q) (H : Word → Word) (g : G)
    (B : G → ProbOracleComp (Repl G (Option G)) Bool) (b : Bool) := do
  let a ← Probability.PMF.uniformOfFintype (ZMod q)
  let pk := power g a
  ProbOracleComp.runWith (host I H g pk b none (fun v => pure (some (power v a)))) (B pk) ∅

noncomputable def hybrid (I : Suite G q) (H : Word → Word) (g : G)
    (p : Shamir.Params (ZMod q) (Fin N)) (L : Finset (Fin N))
    (sim : G × G × G → Hash Word) (A : Adv q L G) (b : Bool) := do
  let a ← Probability.PMF.uniformOfFintype (ZMod q)
  let r ← Probability.PMF.uniformOfFintype (Shamir.Randomness p)
  let sk := Shamir.share p r a
  let pk := power g a
  let commit := fun i => power g (sk i)
  ProbOracleComp.runWith (host I H g pk b [] (fun v => proofs sim v commit (fun i => power v (sk i))))
    (A pk commit (fun j => sk j)) ∅

end Foundations.ThresholdGSROMCCA
