import Definitions.Def_Foundations_SaltedTargetGame

/-! # Adaptive randomized-digest signature security with a native target game

The signature adversary forwards the salted digest and reconstructs the reply.
The hash adversary plants an independent challenger salt at one legal signing
query. A bounded fresh-message forgery is charged to one of these adversaries. -/
namespace Foundations.SaltedAdaptiveSecurity
open SigabaNeo Cslib Cslib.Probability.PMF SaltedTargetRelay
open SaltedTargetGame (View Output repeated)
open RandomizedDigestSign (input)
open MerkleSlotExtraction (test)

noncomputable def forward (p : TCRHash.Params) (H : W → W → W) (q : Fin 1 × W) : ProbOracleComp Ch W :=
  if TCRHash.IsMsg p q.2 then do
    let r ← ProbOracleComp.sample (salt p.keyLen)
    let v ← ProbOracleComp.query (spec := Ch) (0,input H r q.2)
    pure (encodeTuple [v,r])
  else pure []

def messages (H : W → W → W) (l : Log) := l.map (fun z => input H z.2 z.1)
noncomputable def host (S : W → ProbComp W) (q : Fin 1 × W) (l : List W) := (S q.2).eval.map (fun v => (v,l++[q.2]))

theorem simulation (p : TCRHash.Params) (H : W → W → W) (S : W → ProbComp W)
    (A : ProbOracleComp Ch Output) :
    ProbOracleComp.runWith (host S) (ProbOracleComp.simulate (forward p H) A) [] =
    (ProbOracleComp.runWith (honest p (fun r m => S (input H r m))) A []).map (fun z => (z.1,messages H z.2)) := by
  rw [ProbOracleComp.runWith_simulate]
  symm
  apply ProbOracleComp.runWith_map_state _ _ (messages H)
  intro q l
  by_cases hv : TCRHash.IsMsg p q.2
  · simp only [honest,forward,hv,ite_true,ProbOracleComp.runWith_sample_bind,saltLaw,ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_pure,ProbOracleComp.runWith_query,host,PMF.map_bind]
    rw [ProbOracleComp.runWith_sample,saltLaw,PMF.bind_map]
    apply bind_congr_on_support;intro r _
    simp [PMF.map_comp,PMF.bind_map,← PMF.bind_pure_comp,Function.comp_def,messages]
  · simp [honest,forward,hv,ProbOracleComp.runWith_pure]

def baseWins (H : W → W → W) (verify : W → W → Bool) (z : Output × List W) :=
  input H z.1.2.1 z.1.1 ∉ z.2 ∧ verify (input H z.1.2.1 z.1.1) z.1.2.2=true
def wins (p : TCRHash.Params) (H : W → W → W) (verify : W → W → Bool) (Q : ℕ) (z : View) :=
  z.2.length≤Q ∧ TCRHash.IsMsg p z.1.1 ∧ (∀ a∈z.2,a.1≠z.1.1) ∧
    verify (input H z.1.2.1 z.1.1) z.1.2.2=true

theorem advantage (p : TCRHash.Params) (h : Impl TCRHash.sig) (S : W → ProbComp W)
    (verify : W → W → Bool) (A : ProbOracleComp Ch Output) (Q : ℕ) [NeZero Q] :
    let H := NativeSaltedSignature.digest p h
    let sign := fun r m => S (input H r m)
    let real := ProbOracleComp.runWith (honest p sign) A []
    let sig := ProbOracleComp.runWith (host S) (ProbOracleComp.simulate (forward p H) A) []
    (real.map (test (wins p H verify Q))) true ≤ (sig.map (test (baseWins H verify))) true +
      (Q:ENNReal)*(SaltedTargetGame.game p h (SaltedTargetGame.forger p sign A Q)) true := by
  intro H sign real sig
  have hs : sig = real.map (fun z => (z.1,messages H z.2)) := simulation p H S A
  rw [hs,PMF.map_comp]
  apply le_trans _ (add_le_add_right (SaltedTargetGame.loss p h sign A Q) _)
  change (real.map _) true ≤ (real.map _) true + (real.map _) true
  simp only [← PMF.toOuterMeasure_apply_singleton,PMF.toOuterMeasure_map_apply]
  apply le_trans _ (MeasureTheory.measure_union_le (μ:=real.toOuterMeasure) _ _)
  apply real.toOuterMeasure.mono
  intro z hz
  change test (wins p H verify Q) z=true at hz
  have good : wins p H verify Q z := by simpa [test] using hz
  change _ ∨ _
  by_cases fresh : input H z.1.2.1 z.1.1 ∈ messages H z.2
  · right
    obtain ⟨a,ha,he⟩ := List.mem_map.mp fresh
    have hr : repeated p H Q z := ⟨good.1,good.2.1,good.2.2.1,a,ha,he⟩
    change test (repeated p H Q) z=true
    simp [test,hr]
  · left
    change test (baseWins H verify) (z.1,messages H z.2)=true
    simp [test,baseWins,fresh,good.2.2.2]
end Foundations.SaltedAdaptiveSecurity
