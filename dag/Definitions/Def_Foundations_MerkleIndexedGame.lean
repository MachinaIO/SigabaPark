import Definitions.Def_Foundations_MerkleCacheGame

/-! # Indexed-signature security of the independent-slot Merkle experiment

The right-hand experiment generates a challenger key, runs the actual cached
indexed forger, and checks verification and freshness against its host log.
The loss for guessing a node on a depth-d path after Q queries is Qd. -/
namespace Foundations.MerkleIndexedGame
open Cslib Cslib.Probability.PMF MerkleSlotSimulation MerkleSlotKeys MerkleSlotExtraction
open MerkleIndexedForger MerkleSlotExperiment MerkleForwardedLog MerkleCacheGame MerkleTreePlantedNode
variable {I K S W C Coins : Type} [DecidableEq I] [Fintype Coins] [Nonempty Coins]

theorem localGame (gen : Coins → K × S) (fallback : K × S) {N : ℕ} (g : Fin N) (t : Fin N → Coins)
    (pk : K) (sk : S) (serial : K → W) (sign : S → I → W → C) (verify : K → I → W → C → Prop)
    (A : Attacker I K W C) :
    let keys := pool gen fallback t
    let pub := pubSlot keys pk g.val
    (ProbOracleComp.runWith (oracle (sign sk)) (localRun gen fallback g t pk serial sign A) []).map
      (test fun z => coherent z.2 ∧ wins (verify pk) z.1 z.2) =
    (ProbOracleComp.runWith (reference keys pk sk g.val serial sign) (record (A (pub 0)) []) []).map
      (fun z => test (win serial verify (view pub z)) g.val) := by
  classical
  dsimp only
  let keys := pool gen fallback t
  let pub := pubSlot keys pk g.val
  have h := joint keys pk sk g.val serial sign (A (pub 0)) []
  simp only [history,List.reverseRecOn_nil,order,List.flatMap_nil] at h
  change ProbOracleComp.runWith (oracle (sign sk)) (driver keys pk g.val serial sign (record (A (pub 0)) []) []) [] = _ at h
  change (ProbOracleComp.runWith _ (driver keys pk g.val serial sign (record (A (pub 0)) []) [] >>=
    fun z => pure (extract serial (view pub z) g.val)) []).map _ = _
  rw [ProbOracleComp.runWith_bind,h,PMF.bind_map,PMF.map_bind]
  simp only [Function.comp_def,ProbOracleComp.runWith_pure,PMF.pure_map]
  rw [← PMF.bind_pure_comp]
  apply bind_congr_on_support
  intro z _
  congr 1
  simp only [test, decide_eq_decide]
  change (coherent (history pub serial g.val z.1.2) ∧ wins (verify pk)
      (extract serial (view pub z) g.val) (history pub serial g.val z.1.2)) ↔ _
  have hp : pub g.val = pk := by simp [pub,pubSlot]
  simp only [wins,coherent,mem_iff,win,view,hp]
  aesop

noncomputable def signatureGame (gen : Coins → K × S) (fallback : K × S) (N : ℕ) [NeZero N]
    (serial : K → W) (sign : S → I → W → C) (verify : K → I → W → C → Prop) (A : Attacker I K W C) :=
  (uniformOfFintype Coins).bind fun r =>
    let keys := gen r
    (ProbOracleComp.runWith (oracle (sign keys.2)) (forger gen fallback N keys.1 serial sign A) []).map
        (test fun z => wins (verify keys.1) z.1 z.2)

theorem security (gen : Coins → K × S) (fallback : K × S) (d Q : ℕ) (hd : 0<d) [NeZero (Q*d)]
    (serial : K → W) (hinj : Function.Injective serial) (sign : S → I → W → C)
    (verify : K → I → W → C → Prop) (A : Attacker I K W C) :
    ((honestViews gen fallback (Q*d) serial sign A).map (test (good serial verify d Q))) true ≤
      (Q*d : ℕ) * (signatureGame gen fallback (Q*d) serial sign verify A) true := by
  apply (reduction gen fallback d Q hd serial hinj sign verify A).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp only [planted,PMF.map_bind,execution,PMF.map_comp,Function.comp_def]
  rw [PMF.bind_comm]
  apply bind_apply_mono_on_support
  intro r _
  have hc := compareRuns (sign (gen r).2) (verify (gen r).1)
    (MerkleIndexedForger.raw gen fallback (Q*d) (gen r).1 serial sign A) [] [] [] (by rfl) (by simp)
  unfold MerkleIndexedForger.raw at hc
  simp only [ProbOracleComp.runWith_sample_bind,ProbComp.eval_uniform,PMF.map_bind,
    localGame gen fallback] at hc
  convert hc using 1 <;> first | rfl | (dsimp only; simp only [forger,ProbOracleComp.runWith_map,PMF.map_comp]; rfl)

end Foundations.MerkleIndexedGame
