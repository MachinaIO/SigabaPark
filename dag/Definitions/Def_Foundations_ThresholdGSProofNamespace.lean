import Definitions.Def_Foundations_ThresholdGSSeparatedReduction

/-! # A programmable share-proof namespace for threshold GS
Ordinary encryption and ciphertext validation query words prefixed by zero.
Words prefixed by one belong to the local share-proof simulator. The attacker
may query either namespace at any time. The ordinary strong challenger keeps
its own fixed hash, and its hidden calls never touch the local proof table. -/
namespace Foundations.ThresholdGSProofNamespace
open SigabaNeo Cslib ROM ThresholdGSROMCCA ThresholdGSSharedStrong ThresholdGSSeparatedReduction
open ThresholdGSProgrammedReconstruction ThresholdElGamalFull Cslib.Crypto.Protocols.SecretSharing
variable {G S : Type} [CommGroup G] {q N : ℕ} [Fact q.Prime]

def tagged {α : Type} (P : Hash α) : Hash α :=
  ProbOracleComp.simulate (fun w => ProbOracleComp.query (false::w)) P

def suite (I : Suite G q) : Suite G q where
  derive v u := tagged (I.derive v u)
  encrypt := I.encrypt
  tag v d := tagged (I.tag v d)
  prove a y := tagged (I.prove a y)
  verify y w := tagged (I.verify y w)

noncomputable def combined (H : Word → Word) (localH : Word → StateT S PMF Word) :
    Word → StateT S PMF Word
  | true::w => localH w
  | x => fixed H x

theorem taggedLaw {α : Type} (H : Word → Word) (localH : Word → StateT S PMF Word)
    (P : Hash α) (s : S) :
    ProbOracleComp.runWith (combined H localH) (tagged P) s =
      ProbOracleComp.runWith (fixed H) (tagged P) s := by
  simp only [tagged,ProbOracleComp.runWith_simulate,ProbOracleComp.runWith_query]
  rfl

private theorem liftEnc (I : Suite G q) (g pk : G) (m d : Word) :
    enc (suite I) g pk m d = tagged (enc I g pk m d) := by
  simp only [enc,suite,tagged,ProbOracleComp.simulate_bind,ProbOracleComp.simulate_pure,ProbOracleComp.simulate_sample]

private theorem liftCheck (I : Suite G q) (ct : CT G) (d : Word) :
    checkCT (suite I) ct d = tagged (checkCT I ct d) := by
  simp only [checkCT,suite,tagged,ProbOracleComp.simulate_bind]

noncomputable def forward (I : Suite G q) (H : Word → Word) (localH : Word → StateT S PMF Word)
    (g pk : G) (bit : Bool) (decrypt : G → G) (z : Query G) (st : Finset Word × S) :
    PMF (Repl G (Option G) z × Finset Word × S) :=
  match z with
  | .inl (true::w) => (localH w st.2).map fun r => (r.1,st.1,r.2)
  | z => external (suite I) H g pk bit decrypt z st

theorem ports (I : Suite G q) (H : Word → Word) (localH : Word → StateT S PMF Word)
    (g pk : G) (bit : Bool) (decrypt : G → G) :
    ordinary (suite I) (combined H localH) g pk bit decrypt = forward I H localH g pk bit decrypt := by
  funext z st
  rcases st with ⟨ban,s⟩
  cases z with
  | inl w => cases w with
    | nil => simp [ordinary,forward,combined,external,host,fixed]
    | cons b w => cases b <;> simp [ordinary,forward,combined,external,host,fixed]
  | inr z =>
    cases z with
    | inl ms =>
      rcases ms with ⟨m,m',d⟩
      simp only [forward,←externalLaw,ordinary,liftEnc,taggedLaw]
    | inr cd =>
      rcases cd with ⟨ct,d⟩
      simp only [forward,←externalLaw,ordinary,liftCheck,taggedLaw]

noncomputable def game (p : Shamir.Params (ZMod q) (Fin N)) (L : Finset (Fin N))
    (code : G ↪ Word) (issue : Word → StateT S PMF Word) (I : Suite G q)
    (H : Word → Word) (localH : Word → StateT S PMF Word) (g : G) (bit : Bool) (A : Adv q L G) (start : S) := do
  let a ← Probability.PMF.uniformOfFintype (ZMod q)
  let pk := power g a
  let r ← Probability.PMF.uniformOfFintype (Shamir.Randomness p)
  let c := fun j : L => Shamir.share p r 0 j
  ProbOracleComp.runWith (expand (forward I H localH g pk bit (fun v => power v a))
    (fun v w => reconstruct p L code issue g pk v w c))
    (A pk (publicShares p L g pk c) c) (∅,start)

theorem exactGame (p : Shamir.Params (ZMod q) (Fin N)) (L : Finset (Fin N))
    (code : G ↪ Word) (issue : Word → StateT S PMF Word) (I : Suite G q)
    (H : Word → Word) (localH : Word → StateT S PMF Word) (g : G) (bit : Bool) (A : Adv q L G) (start : S) :
    reduced p L code issue (suite I) (combined H localH) g bit A start =
      game p L code issue I H localH g bit A start := by simp only [reduced,game,ports]

/-- Exact synchronization also holds after sampling the external table. -/
theorem sampled (p : Shamir.Params (ZMod q) (Fin N)) (L : Finset (Fin N))
    (code : G ↪ Word) (issue : Word → StateT S PMF Word) (I : Suite G q)
    (tables : PMF (Word → Word)) (localH : Word → StateT S PMF Word) (g : G) (bit : Bool) (A : Adv q L G) (start : S) :
    (tables.bind fun H => reduced p L code issue (suite I) (combined H localH) g bit A start) =
      tables.bind fun H => game p L code issue I H localH g bit A start := by
  simp only [exactGame]

end Foundations.ThresholdGSProofNamespace
