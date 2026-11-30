import Definitions.Def_Foundations_FOBoundedWords

namespace Foundations.FOBoundedWords
open SigabaNeo Cslib Probability ROM FOImageMachineLaw
open scoped ENNReal


theorem false_positive_bound (p : ROM.Params) (E : Domain p → Word → Word) (D : Word → Option (Domain p))
    (correct : ∀ m r,D (FORealChallenge.encryption p E m r)=some m)
    (x : Domain p) (A : Machine 2) (view : Word → Word) (ε : ℝ≥0∞)
    (spread : ∀ m c,(uniformWord p.outLen).toOuterMeasure {r | E m r=c}≤ε)
    (Q : ℕ) (budget : ∀ c,(A.machine.runOracle A.time (view c)).IsCostBounded (Sum.elim (fun _ => 0) price) Q) :
    let P := fun c => FOQueryEvent.observe x.val (A.machine.runOracle A.time (view c))
    let μ := PMF.uniformOfFintype (FORealChallenge.Bits p)
    let enc := FORealChallenge.encryption p E
    let ideal := μ.bind fun r =>
      (ProbOracleComp.runWith (FOPublicImageList.host μ enc (enc x r) (parse p) List.ofFn)
        (P (enc x r)) (FOPublicImageList.singleton x r)).map (fun z => z.1.2)
    CloseTo ((FORealChallenge.realGame p (code p) E D (parse p) x P).map Prod.snd) ideal (Q*ε) := by
  sorry

end Foundations.FOBoundedWords
