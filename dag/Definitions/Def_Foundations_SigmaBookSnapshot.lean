import Definitions.Def_Foundations_FSNativeSnapshot

/-! Cut an arbitrary native interactive prover immediately before the marked
verifier reply. The initial and repeated continuations share that snapshot
and run with independent verifier challenges and independent machine coins. -/
namespace Foundations.SigmaBookSnapshot
open SigabaNeo Cslib FSSavedRun FSNativeSnapshot
abbrev W := List Bool
abbrev Q := Fin 1 × W
abbrev Log := List (W × W)
noncomputable def verifier (h : ℕ) (q : Q) (log : Log) :=
  (uniformWord h).map (fun c => (c,log++[(q.2,c)]))
def finish (w : W) : Split.Prog Q W W := pure w
noncomputable def observed (A : Machine 1) (h : ℕ) (x : W) (j : ℕ) :=
  (walk (verifier h) (A.machine.runOracle A.time x >>= finish) []).map (observe j)
noncomputable def cut (A : Machine 1) (h : ℕ) (x : W) (j : ℕ) :=
  save A.machine (verifier h) finish A.time (A.machine.initialConfig x) [] j
theorem original (A : Machine 1) (h : ℕ) (x : W) (j : ℕ) :
    observed A h x j=(cut A h x j).bind (fun n => after (verifier h) (decode A.machine finish n)) := by
  rw [observed,factor,←initial A (verifier h) finish x [] j,PMF.bind_map]
  rfl
noncomputable def rerun (A : Machine 1) (h : ℕ) (x : W) (j : ℕ) :=
  (observed A h x j).bind fun z => (after (verifier h) z.1).map (fun z' => (z,z'))
private theorem sameCut (h : ℕ) (k : Cut Q Log W) (z) (hz : z∈(after (verifier h) k).support) : z.1=k := by
  cases k with
  | inl a =>
    rw [after,PMF.mem_support_pure_iff] at hz
    subst z;rfl
  | inr f =>
    obtain ⟨q,s,cont⟩ := f
    rw [after,PMF.mem_support_bind_iff] at hz
    obtain ⟨r,_,hr⟩ := hz
    obtain ⟨w,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
    rfl
theorem coupled (A : Machine 1) (h : ℕ) (x : W) (j : ℕ) :
    rerun A h x j=(cut A h x j).bind (fun n =>
      let μ := after (verifier h) (decode A.machine finish n)
      μ.bind (fun z => μ.map (fun z' => (z,z')))) := by
  rw [rerun,original,PMF.bind_bind]
  apply congrArg (PMF.bind _)
  funext n
  let k := decode A.machine finish n
  apply Probability.PMF.bind_congr_on_support
  intro z hz
  change z∈(after (verifier h) k).support at hz
  have eq := sameCut h k z hz
  change (after (verifier h) z.1).map _=(after (verifier h) k).map _
  rw [eq]
end Foundations.SigmaBookSnapshot
