import Definitions.Def_Foundations_MerkleTreeOracle
import Definitions.Def_Foundations_MerkleTreePlantedNode

/-! # Adaptive signing at a planted indexed-signature slot

The signing simulator stores the chronological path visits. Each node uses
the position of its first visit as its key index. Only the selected index
uses the challenger public key and forwards requests to the indexed signing
oracle. A fresh path is entered before its certificates are made so the parent
can authenticate the planted child's public key on its first visit. -/
namespace Foundations.MerkleSlotSimulation
open Cslib IndexedSignatureTree MerkleTreeOracle

variable {I K S W C α : Type} [DecidableEq I]
abbrev Visits (I : Type) := List (List I)
abbrev Indexed (I W C : Type) := fun _ : I × W => C

def target (g : ℕ) (seen : Visits I) (v : Node I) := seen.idxOf v = g

def publicKey (pool : ℕ → K × S) (pk : K) (g : ℕ) (seen : Visits I) (v : Node I) :=
  if seen.idxOf v = g then pk else (pool (seen.idxOf v)).1

def paired (pool : ℕ → K × S) (pk : K) (sk : S) (g : ℕ) (seen : Visits I) (v : Node I) :=
  if seen.idxOf v = g then (pk,sk) else pool (seen.idxOf v)

theorem visible (pool : ℕ → K × S) (pk : K) (sk : S) (g : ℕ) (seen : Visits I) (v : Node I) :
    publicKey pool pk g seen v = (paired pool pk sk g seen v).1 := by
  simp [publicKey,paired]; split <;> rfl

def issue (pool : ℕ → K × S) (g : ℕ) (seen : Visits I) (sign : S → I → W → C)
    (v : Node I) (i : I) (w : W) : ProbOracleComp (Indexed I W C) C :=
  if seen.idxOf v = g then ProbOracleComp.query (i,w) else pure (sign (pool (seen.idxOf v)).2 i w)

noncomputable def host (sign : S → I → W → C) (sk : S) (q : I × W) (u : Unit) := PMF.pure (sign sk q.1 q.2,u)

theorem signing (pool : ℕ → K × S) (pk : K) (sk : S) (g : ℕ) (seen : Visits I)
    (sign : S → I → W → C) (v : Node I) (i : I) (w : W) :
    ProbOracleComp.runWith (host sign sk) (issue pool g seen sign v i w) () =
      PMF.pure (sign (paired pool pk sk g seen v).2 i w,()) := by
  by_cases h : seen.idxOf v = g <;>
    simp [issue,paired,h,ProbOracleComp.runWith_query,host,ProbOracleComp.runWith_pure]

def path (pool : ℕ → K × S) (pk : K) (g : ℕ) (seen : Visits I)
    (serial : K → W) (sign : S → I → W → C) (m : W) : Node I → List I →
      ProbOracleComp (Indexed I W C) (PathSig K C)
  | _, [] => pure ([],none)
  | v, [i] => do
    let c ← issue pool g seen sign v i m
    pure ([],some c)
  | v, i::j::rest => do
    let w := publicKey pool pk g seen (v++[i])
    let c ← issue pool g seen sign v i (serial w)
    let tail ← path pool pk g seen serial sign m (v++[i]) (j::rest)
    pure ((w,c)::tail.1,tail.2)

theorem pathLaw (pool : ℕ → K × S) (pk : K) (sk : S) (g : ℕ) (seen : Visits I)
    (serial : K → W) (sign : S → I → W → C) (m : W) : ∀ (v p : List I),
    ProbOracleComp.runWith (host sign sk) (path pool pk g seen serial sign m v p) () =
      PMF.pure (signPath (paired pool pk sk g seen) serial sign m v p,())
  | _, [] => by simp [path,signPath,ProbOracleComp.runWith_pure]
  | v, [i] => by simp [path,signPath,ProbOracleComp.runWith_bind,signing pool pk sk,ProbOracleComp.runWith_pure]
  | v, i::j::rest => by
    simp only [path,ProbOracleComp.runWith_bind,signing pool pk sk,PMF.pure_bind,
      pathLaw pool pk sk g seen serial sign m (v++[i]) (j::rest),ProbOracleComp.runWith_pure]
    rw [visible pool pk sk]
    rfl

def raw (pool : ℕ → K × S) (pk : K) (g : ℕ) (serial : K → W) (sign : S → I → W → C)
    (q : W × List I) : StateT (Visits I) (ProbOracleComp (Indexed I W C)) (PathSig K C) :=
  fun seen => do
    let next := seen ++ touched [] q.2
    let out ← path pool pk g next serial sign q.1 [] q.2
    pure (out,next)

def driver (pool : ℕ → K × S) (pk : K) (g : ℕ) (serial : K → W) (sign : S → I → W → C)
    (A : ProbOracleComp (SignReply I W K C) α) : StateT (Visits I) (ProbOracleComp (Indexed I W C)) α :=
  OracleComp.interpret (OracleComp.sumHandler
    (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n)))
    (raw pool pk g serial sign)) A

noncomputable def reference (pool : ℕ → K × S) (pk : K) (sk : S) (g : ℕ)
    (serial : K → W) (sign : S → I → W → C) (q : W × List I) (seen : Visits I) :=
  let next := seen ++ touched [] q.2
  PMF.pure (signPath (paired pool pk sk g next) serial sign q.1 [] q.2,next)

theorem execution (pool : ℕ → K × S) (pk : K) (sk : S) (g : ℕ) (serial : K → W)
    (sign : S → I → W → C) (A : ProbOracleComp (SignReply I W K C) α) (seen : Visits I) :
    (ProbOracleComp.runWith (host sign sk) (driver pool pk g serial sign A seen) ()).map Prod.fst =
      ProbOracleComp.runWith (reference pool pk sk g serial sign) A seen := by
  induction A using ProbOracleComp.induction generalizing seen with
  | pure a =>
    change (ProbOracleComp.runWith _ (pure (a,seen)) ()).map Prod.fst = _
    simp [ProbOracleComp.runWith_pure]
  | sample_bind n cont ih =>
    simp only [driver,OracleComp.interpret_bind,ProbOracleComp.sample_unifFin,OracleComp.interpret_query,
      OracleComp.sumHandler]
    change (ProbOracleComp.runWith _ (((ProbOracleComp.sample (ProbComp.unifFin n)) >>= fun a => pure (a,seen)) >>=
      fun z => driver pool pk g serial sign (cont z.1) z.2) ()).map Prod.fst =
      ProbOracleComp.runWith _ (ProbOracleComp.sample (ProbComp.unifFin n) >>= cont) seen
    simp only [bind_assoc,pure_bind,ProbOracleComp.runWith_sample_bind,PMF.map_bind,ih]
  | query_bind q cont ih =>
    simp only [driver,OracleComp.interpret_bind,ProbOracleComp.query,OracleComp.interpret_query,
      OracleComp.sumHandler]
    change (ProbOracleComp.runWith _ (raw pool pk g serial sign q seen >>=
      fun z => driver pool pk g serial sign (cont z.1) z.2) ()).map Prod.fst =
      ProbOracleComp.runWith _ (ProbOracleComp.query q >>= cont) seen
    simp only [raw,bind_assoc,pure_bind,ProbOracleComp.runWith_bind,pathLaw pool pk sk,PMF.pure_bind,
      ProbOracleComp.runWith_query,reference,ih]

end Foundations.MerkleSlotSimulation
