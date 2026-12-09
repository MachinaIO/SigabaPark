import Definitions.Def_Foundations_MerkleBirthdayGame
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount

/-! # The ordinary stateless Merkle signer under a query bound

A client satisfying the structural query bound observes only genuine sampled
signatures. Its signing interface uses the standard stateless implementation
and has no exhaustion reply or transcript eligibility condition. -/
namespace Foundations.MerkleStatelessSecurity
open Cslib Cslib.Probability.PMF IndexedSignatureTree MerkleIndexedForger MerkleTreeOracle
open MerkleSlotExperiment MerkleScheduledGame MerkleOnlineLeaves MerkleBirthdayGame MerkleDerivationGame
variable {I K W C α S Coins : Type}
abbrev Reply (I K W C : Type) := fun _ : W => List I × PathSig K C

def adapt (abort : α) (A : ProbOracleComp (Reply I K W C) α) : User I K W C α :=
  match A with
  | .pure a => pure a
  | .liftBind (.inl n) k => .liftBind (.inl n) fun i => adapt abort (k i)
  | .liftBind (.inr m) k => .liftBind (.inr m) fun v =>
    match v with
    | some z => adapt abort (k z)
    | none => pure abort

theorem exactRun [Fintype I] [Nonempty I] (d Q : ℕ) (abort : α) (A : ProbOracleComp (Reply I K W C) α)
    (h : ProbOracleComp.IsQueryBounded A Q) :
    online d (adapt abort A) Q = ProbOracleComp.simulate (leaf (d:=d)) A := by
  induction h with
  | pure a n => rfl
  | liftBind q k n _ ih =>
    cases q with
    | inl z =>
      change (ProbOracleComp.sample (ProbComp.unifFin z) >>= fun i => online d (adapt abort (k i)) n) =
        ProbOracleComp.simulate _ (ProbOracleComp.sample (ProbComp.unifFin z) >>= k)
      simp only [ProbOracleComp.simulate_bind,ProbOracleComp.simulate_sample,ih]
    | inr m =>
      change online d (adapt abort (.liftBind (.inr m) k)) (n+1) =
        ProbOracleComp.simulate (leaf (d:=d)) (ProbOracleComp.query (spec:=Reply I K W C) m >>= k)
      rw [adapt.eq_3,online.eq_4]
      simp only [ProbOracleComp.simulate_bind,ProbOracleComp.simulate_query,leaf,bind_assoc,pure_bind,ih]

theorem security {q : ℕ} [NeZero q] [Fintype Coins] [Nonempty Coins]
    (gen : Coins → K × S) (fallback : K × S) (d Q : ℕ) (hd : 0<d) [NeZero (Q*d)]
    (serial : K → W) (hinj : Function.Injective serial) (sign : S → Fin q → W → C)
    (verify : K → Fin q → W → C → Prop) (U : K → ProbOracleComp (Reply (Fin q) K W C) (Forgery (Fin q) K W C))
    (bounded : ∀ pk,ProbOracleComp.IsQueryBounded (U pk) Q) (prf : PMF (Addr d (Fin q) → Coins)) :
    let A := MerkleIndexedForger.stateless d U
    let D := distinguish gen serial sign d Q verify A
    ((eventGame gen serial sign d A prf (fresh serial verify d)) true).toReal ≤
      |((experiment prf D) true).toReal-((experiment (uniformOfFintype _) D) true).toReal| +
      (Q*d : ℕ)*((MerkleIndexedGame.signatureGame gen fallback (Q*d) serial sign verify A) true).toReal +
      Q.choose 2 / (q:ℝ)^d := by
  classical
  let stop : Forgery (Fin q) K W C := (serial fallback.1,[],[],sign fallback.2 0 (serial fallback.1))
  have eq : (fun k => online d (adapt stop (U k)) Q) = MerkleIndexedForger.stateless d U :=
    funext (fun k => exactRun d Q stop (U k) (bounded k))
  have result := MerkleBirthdayGame.security gen fallback d Q hd serial hinj sign verify (fun k => adapt stop (U k)) prf
  dsimp only at result ⊢
  rwa [eq] at result
end Foundations.MerkleStatelessSecurity
