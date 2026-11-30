import Definitions.Def_Foundations_ThresholdElGamalFull
import CslibFrontier.Languages.Probabilistic.Oracle.Run

/-! Exercise 22.8. An adaptive adversary submits left/right encryption
queries or asks for a fresh encryption of a chosen message with all its server
shares. Both games use the same fixed message type. The reduction samples a
sharing of zero for the corrupt parties. It computes public commitments for
all servers and raises them to its own fresh encryption exponents. -/
namespace Foundations.ThresholdElGamalFull
open Cslib Cslib.Crypto.Protocols.SecretSharing
variable {q N : ℕ} [Fact q.Prime] {G Msg Ct Key : Type} [CommGroup G]

abbrev Queries (Msg : Type) := Sum (Msg × Msg) Msg
def reply (N : ℕ) (G Ct : Type) {Msg : Type} : Queries Msg → Type
  | .inl _ => G × Ct
  | .inr _ => (G × Ct) × (Fin N → G)

noncomputable def encOracle (c : Cipher G Msg Ct Key) (g pk : G) (b : Bool) (m : Msg × Msg) :
    ProbComp (G × Ct) := do
  let r ← ProbComp.uniform (ZMod q)
  ciphertext c g pk (if b then m.2 else m.1) r

noncomputable def serverOracle (c : Cipher G Msg Ct Key) (g pk : G) (b : Bool)
    (sk : Fin N → ZMod q) : (x : Queries Msg) → ProbComp (reply N G Ct x)
  | .inl x => encOracle (q := q) c g pk b x
  | .inr m => do
    let r ← ProbComp.uniform (ZMod q)
    let ct ← ciphertext c g pk m r
    pure (ct,fun i => decryptShare ct.1 (sk i))

abbrev Adversary (L : Finset (Fin N)) (q : ℕ) (G Msg Ct : Type) :=
  G → (L → ZMod q) → ProbOracleComp (reply N G Ct (Msg := Msg)) Bool

noncomputable def thresholdGame (p : Shamir.Params (ZMod q) (Fin N)) (L : Finset (Fin N))
    (c : Cipher G Msg Ct Key) (g : G) (A : Adversary L q G Msg Ct) (b : Bool) : PMF Bool :=
  ProbComp.eval do
    let (pk,sk) ← keygen p g
    (A pk (fun j => sk j)).run (serverOracle c g pk b sk)

noncomputable def ordinaryGame (c : Cipher G Msg Ct Key) (g : G)
    (B : G → ProbOracleComp (fun _ : Msg × Msg => G × Ct) Bool) (b : Bool) : PMF Bool :=
  ProbComp.eval do
    let a ← ProbComp.uniform (ZMod q)
    (B (power g a)).run (encOracle (q := q) c g (power g a) b)

noncomputable def auxiliary (c : Cipher G Msg Ct Key) (g pk : G) (h : Fin N → G) (m : Msg) :
    ProbComp ((G × Ct) × (Fin N → G)) := do
  let r ← ProbComp.uniform (ZMod q)
  let ct ← ciphertext c g pk m r
  pure (ct, fun i => power (h i) r)

noncomputable def substitute (c : Cipher G Msg Ct Key) (g pk : G) (h : Fin N → G) :
    (x : Queries Msg) → ProbOracleComp (fun _ : Msg × Msg => G × Ct) (reply N G Ct x)
  | .inl x => ProbOracleComp.query x
  | .inr m => ProbOracleComp.sample (auxiliary (q := q) c g pk h m)

noncomputable def reduction (p : Shamir.Params (ZMod q) (Fin N)) (L : Finset (Fin N))
    (c : Cipher G Msg Ct Key) (g : G) (A : Adversary L q G Msg Ct) (pk : G) :
    ProbOracleComp (fun _ : Msg × Msg => G × Ct) Bool := do
  let r ← ProbOracleComp.sample (ProbComp.uniform (Shamir.Randomness p))
  let w := fun j : L => Shamir.share p r 0 j
  ProbOracleComp.simulate (substitute (q := q) c g pk (publicShares p L g pk w)) (A pk w)

private theorem honest_aux (c : Cipher G Msg Ct Key) (g pk : G) (b : Bool) (sk : Fin N → ZMod q)
    (m : Msg) : auxiliary (q := q) c g pk (fun i => power g (sk i)) m = serverOracle c g pk b sk (.inr m) := by
  unfold auxiliary serverOracle ciphertext
  congr 1
  funext r
  simp only [bind_map_left]
  congr 1
  funext e
  simp [power,decryptShare,pow_right_comm]
  rfl

theorem game_eq (p : Shamir.Params (ZMod q) (Fin N)) (L : Finset (Fin N)) (hL : L.card=p.threshold)
    (c : Cipher G Msg Ct Key) (g : G) (hg : g^q=1) (A : Adversary L q G Msg Ct) (b : Bool) :
    ordinaryGame (q := q) c g (reduction p L c g A) b = thresholdGame p L c g A b := by
  unfold ordinaryGame thresholdGame keygen
  simp only [ProbComp.eval_bind,ProbComp.eval_uniform,ProbComp.eval_pure,PMF.bind_bind,PMF.pure_bind]
  congr 1
  funext a
  let pk := power g a
  let view := fun (secret : ZMod q) (r : Shamir.Randomness p) (j : L) => Shamir.share p r secret j
  let finish := fun w : L → ZMod q =>
    ProbComp.eval ((ProbOracleComp.simulate (substitute (q := q) c g pk (publicShares p L g pk w))
      (A pk w)).run (encOracle (q := q) c g pk b))
  have hv := Shamir.view_indist_of_tailSampler p (Shamir.uniformTailSampler p) L
    (show ¬Shamir.authorized p L by unfold Shamir.authorized;omega) 0 a
  change (PMF.map (view 0) (Probability.PMF.uniformOfFintype _)) =
    (PMF.map (view a) (Probability.PMF.uniformOfFintype _)) at hv
  have hp := congrArg (fun μ : PMF (L → ZMod q) => μ.bind finish) hv
  simp only [PMF.bind_map] at hp
  unfold reduction
  rw [ProbOracleComp.run_bind,ProbOracleComp.run_sample,ProbComp.eval_bind,ProbComp.eval_uniform]
  refine hp.trans ?_
  congr 1
  funext r
  dsimp only [Function.comp_apply,finish]
  rw [ProbOracleComp.run_simulate]
  congr 2
  funext x
  cases x with
  | inl x => exact ProbOracleComp.run_query .. 
  | inr m =>
    unfold substitute
    refine (ProbOracleComp.run_sample (auxiliary (q := q) c g pk (publicShares p L g pk (view a r)) m) (encOracle (q := q) c g pk b)).trans ?_
    have he : publicShares p L g pk (view a r) = fun i => power g (Shamir.share p r a i) :=
      funext (publicShares_real p L hL g hg a r)
    rw [he]
    exact honest_aux .. 

end Foundations.ThresholdElGamalFull
