import Definitions.Def_Foundations_FDHTargetEmbedding
import Definitions.Def_Foundations_Signature

open Foundations SigabaNeo Cslib ROM FDHROM FDHTargetEmbedding

/-- In the ROM, every fresh forgery at a designated programmed FDH message yields a preimage of the supplied challenge. The public handler receives only the image and can answer all other adaptive signing and hash requests. This fixed-message planting step has zero statistical loss. -/
theorem solution (h : ROM.Params) (allowed : Word → Bool) (f : Word → Word) (m x input : Word)
    (valid : m.length ≤ h.maxInput) (A : Machine 2) :
    prob (A.runWith (simulated h allowed f) input (seeded empty m x)) (fun r =>
      f r.1 = f x ∧ m ∉ r.2.schemeLog) ≤
    prob (A.runWith (handler h allowed f m (f x) []) input empty) (fun r => f r.1 = f x) := by
  classical
  let privateH := handler h allowed f m (f x) x
  let publicH := handler h allowed f m (f x) []
  let fresh := fun r : Word × State => f r.1 = f x ∧ m ∉ r.2.schemeLog
  have rep := ProbOracleComp.runWith_map_state privateH (simulated h allowed f)
    (fun t => seeded t m x) (represent h allowed f m x valid) (A.machine.runOracle A.time input) empty
  have same : prob (A.runWith (simulated h allowed f) input (seeded empty m x)) fresh =
      prob (A.runWith privateH input empty) fresh := by
    unfold prob
    rw [← show (A.runWith privateH input empty).map (Prod.map id (fun t => seeded t m x)) = A.runWith (simulated h allowed f) input (seeded empty m x) from rep,
      PMF.toOuterMeasure_map_apply]
    rfl
  have good : prob (A.runWith privateH input empty) fresh = prob (A.runWith publicH input empty) fresh := by
    unfold prob
    rw [PMF.toOuterMeasure_apply,PMF.toOuterMeasure_apply]
    congr 1
    apply tsum_congr
    rintro ⟨a,t⟩
    by_cases hf : fresh (a,t)
    · simp only [Set.indicator_of_mem (show (a,t) ∈ {r | fresh r} from hf)]
      exact (untilSigned h allowed f m x).run_apply (A.machine.runOracle A.time input) empty a t hf.2
    · simp [Set.indicator_of_notMem,hf]
  exact (same.trans good).le.trans (Signature.prob_mono _ (fun _ hr => hr.1))
