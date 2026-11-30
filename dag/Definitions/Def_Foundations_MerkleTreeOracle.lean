import Definitions.Def_Foundations_MerkleSignatureLeaves
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith

/-! # The key-derivation oracle hop for Merkle indexed signatures

Boneh–Shoup Theorem 14.6. A PRF distinguisher answers a nonce signing query by
deriving each successive internal child's coins with one oracle request. It
starts with an independently generated root. The same distinguisher accepts
any fixed key-derivation table, including a random-function table shared by
all queries. -/
namespace Foundations.MerkleTreeOracle
open Cslib IndexedSignatureTree
variable {I K S W C Coins : Type}
abbrev Resp (I Coins : Type) := fun _ : List I => Coins
abbrev PathSig (K C : Type) := List (K × C) × Option C

def keys (root : K × S) (gen : Coins → K × S) (F : List I → Coins) :
    List I → K × S
  | [] => root
  | i::tail => gen (F (i::tail))

noncomputable def answer (gen : Coins → K × S) (serial : K → W) (sign : S → I → W → C)
    (m : W) (v : List I) (current : K × S) : List I → ProbOracleComp (Resp I Coins) (PathSig K C)
  | [] => pure ([],none)
  | [i] => pure ([],some (sign current.2 i m))
  | i::j::tail => do
      let child := v++[i]
      let coins ← ProbOracleComp.query (spec := Resp I Coins) child
      let k := gen coins
      let sig ← answer gen serial sign m child k (j::tail)
      pure (((k.1,sign current.2 i (serial k.1))::sig.1),sig.2)

noncomputable def oracle (F : List I → Coins) (v : List I) (st : Unit) := PMF.pure (F v,st)

theorem step (root : K × S) (gen : Coins → K × S) (F : List I → Coins)
    (serial : K → W) (sign : S → I → W → C) (m : W) :
    ∀ (v path : List I), ProbOracleComp.runWith (oracle F)
      (answer gen serial sign m v (keys root gen F v) path) () =
      PMF.pure (signPath (keys root gen F) serial sign m v path,()) 
  | _, [] => by simp [answer,signPath,ProbOracleComp.runWith_pure]
  | _, [i] => by simp [answer,signPath,ProbOracleComp.runWith_pure]
  | v,i::j::tail => by
      have h : keys root gen F (v++[i]) = gen (F (v++[i])) := by cases v <;> rfl
      simp only [answer,ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query,oracle,PMF.pure_bind]
      rw [← h,step root gen F serial sign m (v++[i]) (j::tail)]
      simp [ProbOracleComp.runWith_pure,signPath]

abbrev SignReply (I W K C : Type) := fun _ : W × List I => PathSig K C

theorem transcript (root : K × S) (gen : Coins → K × S) (F : List I → Coins)
    (serial : K → W) (sign : S → I → W → C) {α : Type}
    (A : ProbOracleComp (SignReply I W K C) α) :
    ProbOracleComp.runWith (oracle F)
      (ProbOracleComp.simulate (fun (q : W × List I) => answer gen serial sign q.1 [] root q.2) A) () =
    ProbOracleComp.runWith (fun (q : W × List I) (st : Unit) =>
      PMF.pure (signPath (keys root gen F) serial sign q.1 [] q.2,st)) A () := by
  rw [ProbOracleComp.runWith_simulate]
  congr 1
  funext q st
  exact step root gen F serial sign q.1 [] q.2

/-- Integrating the pointwise simulator over either experiment gives the
same acceptance distribution for any final test of the transcript. -/
theorem distribution (root : K × S) (gen : Coins → K × S)
    (tables : PMF (List I → Coins)) (serial : K → W) (sign : S → I → W → C)
    (A : ProbOracleComp (SignReply I W K C) Bool) :
    (tables.bind fun F => ProbOracleComp.runWith (oracle F)
      (ProbOracleComp.simulate (fun (q : W × List I) => answer gen serial sign q.1 [] root q.2) A) ()) =
    tables.bind fun F => ProbOracleComp.runWith (fun (q : W × List I) (st : Unit) =>
      PMF.pure (signPath (keys root gen F) serial sign q.1 [] q.2,st)) A () := by
  simp_rw [transcript root gen]

/-- Counting requests to the key-derivation oracle charges each proper
nonempty prefix once per signing query, even if that path was signed before. -/
theorem queries (root : K × S) (gen : Coins → K × S) (F : List I → Coins)
    (serial : K → W) (sign : S → I → W → C) (m : W) :
    ∀ (v path : List I) (calls : ℕ), ProbOracleComp.runWith
      (fun (w : List I) (n : ℕ) => PMF.pure (F w,n+1))
      (answer gen serial sign m v (keys root gen F v) path) calls =
      PMF.pure (signPath (keys root gen F) serial sign m v path,calls+(path.length-1))
  | _, [], _ => by simp [answer,signPath,ProbOracleComp.runWith_pure]
  | _, [i], _ => by simp [answer,signPath,ProbOracleComp.runWith_pure]
  | v,i::j::tail,n => by
      have h : keys root gen F (v++[i]) = gen (F (v++[i])) := by cases v <;> rfl
      simp only [answer,ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query,PMF.pure_bind]
      rw [← h,queries root gen F serial sign m (v++[i]) (j::tail) (n+1)]
      simp [ProbOracleComp.runWith_pure,signPath,Nat.add_right_comm,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

end Foundations.MerkleTreeOracle
