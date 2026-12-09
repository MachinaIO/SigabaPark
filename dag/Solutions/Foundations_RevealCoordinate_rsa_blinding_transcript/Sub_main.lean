import Definitions.Def_Foundations_RevealCoordinate

open Foundations Foundations.RevealCoordinate SigabaNeo Foundations.RevealTapeDriver
open Foundations.ThresholdFormulaLookup (lookup)

theorem solution {n k : ℕ} [NeZero n] (A : Machine 1) (R e : ℕ) (y : ZMod n)
    (z : Fin k → ZMod n) (m : Fin k → Bool) (wire : ZMod n → W) (hw : ∀ x,(wire x).length≤R) :
    let t := rows (wire ∘ z) m (List.finRange k)
    let x := rsaPublic e y z m wire
    (simulate A (R+1) t).run x=(A.runWith (logged (fun q => lookup q [] t)) x []).map Prod.fst := by
  exact Foundations.RevealCoordinate.rsaTranscript A R e y z m wire hw
