import Definitions.Def_Foundations_MerkleSlotExtraction

/-! # An indexed-signature adversary for the Merkle construction

The challenger supplies one public key. The reduction privately samples its
target slot and the remaining key-generation coins, logs the actual nonce and
message of each request, and extracts the first unissued edge of the forgery.
The external signing interface is guarded by the index cache. For stateless
signing a separate adapter samples the leaf privately for each message. -/
namespace Foundations.MerkleIndexedForger
open Cslib MerkleSlotSimulation MerkleSlotKeys MerkleSlotExtraction MerkleTreeOracle
variable {I K S W C Coins α : Type} [DecidableEq I]
abbrev Forgery (I K W C : Type) := W × List I × PathSig K C
abbrev Log (I W : Type) := List (List I × W)

def record (A : ProbOracleComp (SignReply I W K C) α) (l : Log I W) :
    ProbOracleComp (SignReply I W K C) (α × Log I W) :=
  match A with
  | .pure a => pure (a,l)
  | .liftBind (.inl n) k => ProbOracleComp.sample (ProbComp.unifFin n) >>= fun i => record (k i) l
  | .liftBind (.inr q) k => ProbOracleComp.query q >>= fun a => record (k a) (l++[(q.2,q.1)])

def view (publicSlot : ℕ → K) (out : (Forgery I K W C × Log I W) × Visits I) : View I K W C :=
  ⟨publicSlot,out.1.2,out.1.1.1,out.1.1.2.1,out.1.1.2.2.1,out.1.1.2.2.2⟩

noncomputable def localRun (gen : Coins → K × S) (fallback : K × S) {N : ℕ}
    (g : Fin N) (t : Fin N → Coins) (pk : K) (serial : K → W) (sign : S → I → W → C)
    (A : K → ProbOracleComp (SignReply I W K C) (Forgery I K W C)) :
    ProbOracleComp (Indexed I W C) (Option (I × W × C)) := do
  let keys := pool gen fallback t
  let publicSlot := fun j : ℕ => if j=g.val then pk else (keys j).1
  let out ← driver keys pk g.val serial sign (record (A (publicSlot 0)) []) []
  pure (extract serial (view publicSlot out) g.val)

noncomputable def raw (gen : Coins → K × S) [Fintype Coins] [Nonempty Coins] (fallback : K × S)
    (N : ℕ) [NeZero N] (pk : K) (serial : K → W) (sign : S → I → W → C)
    (A : K → ProbOracleComp (SignReply I W K C) (Forgery I K W C)) :
    ProbOracleComp (Indexed I W C) (Option (I × W × C)) := do
  let g ← ProbOracleComp.sample (ProbComp.uniform (Fin N))
  let t ← ProbOracleComp.sample (ProbComp.uniform (Fin N → Coins))
  localRun gen fallback g t pk serial sign A

noncomputable def forger (gen : Coins → K × S) [Fintype Coins] [Nonempty Coins] (fallback : K × S)
    (N : ℕ) [NeZero N] (pk : K) (serial : K → W) (sign : S → I → W → C)
    (A : K → ProbOracleComp (SignReply I W K C) (Forgery I K W C)) :=
  Prod.fst <$> MerkleIndexCache.cached (raw gen fallback N pk serial sign A) []

theorem legal (gen : Coins → K × S) [Fintype Coins] [Nonempty Coins] [Fintype I] (fallback : K × S)
    (N : ℕ) [NeZero N] (pk : K) (sk : S) (serial : K → W) (sign : S → I → W → C)
    (A : K → ProbOracleComp (SignReply I W K C) (Forgery I K W C)) (out : Option (I × W × C)) (log : List I)
    (h : (out,log) ∈ (ProbOracleComp.runWith (MerkleIndexCache.logged (sign sk))
        (forger gen fallback N pk serial sign A) []).support) :
    log.Nodup ∧ log.length≤Fintype.card I := by
  simp only [forger,ProbOracleComp.runWith_map,PMF.mem_support_map_iff] at h
  obtain ⟨⟨z,l⟩,hz,he⟩ := h
  cases he
  exact MerkleIndexCache.distinct (sign sk) _ _ hz

theorem localLaw (gen : Coins → K × S) (fallback : K × S) {N : ℕ} (g : Fin N)
    (t : Fin N → Coins) (pk : K) (sk : S) (serial : K → W) (sign : S → I → W → C)
    (A : K → ProbOracleComp (SignReply I W K C) (Forgery I K W C)) :
    let keys := pool gen fallback t
    let pub := fun j : ℕ => if j=g.val then pk else (keys j).1
    (ProbOracleComp.runWith (host sign sk) (localRun gen fallback g t pk serial sign A) ()).map Prod.fst =
      (ProbOracleComp.runWith (reference keys pk sk g.val serial sign) (record (A (pub 0)) []) []).map
        (fun z => extract serial (view pub z) g.val) := by
  dsimp only
  rw [← execution]
  simp [localRun,ProbOracleComp.runWith_bind,ProbOracleComp.runWith_pure,PMF.map_bind,PMF.map_comp,
    ← PMF.bind_pure_comp,Function.comp_def]

noncomputable def leaf {d : ℕ} [Fintype I] [Nonempty I] (m : W) :
    ProbOracleComp (SignReply I W K C) (List I × PathSig K C) := do
  let n ← ProbOracleComp.sample (ProbComp.uniform (Fin d → I))
  let p := List.ofFn n
  let sig ← ProbOracleComp.query (spec := SignReply I W K C) (m,p)
  pure (p,sig)

noncomputable def stateless (d : ℕ) [Fintype I] [Nonempty I]
    (A : K → ProbOracleComp (fun _ : W => List I × PathSig K C) (Forgery I K W C)) (pk : K) :=
  ProbOracleComp.simulate (leaf (d := d)) (A pk)

end Foundations.MerkleIndexedForger
