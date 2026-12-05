import Definitions.Def_Foundations_EnhancedDigestGame

open Foundations Foundations.EnhancedDigestGame Cslib SigabaNeo EnhancedDigestSignature
variable {State : Type}

theorem solution (H : W → W → W) (V : W → W → W → Bool) (salt : ProbComp W)
    (keys : ProbComp (W × W)) (sign : W → W → ProbComp W) (A : Attacker State) :
    let game := keys.eval.bind fun (pk,sk) => (real H salt sign A pk sk).eval
    let sig := keys.eval.bind fun (pk,sk) =>
      (ProbOracleComp.runWith (oracle sign sk) (wrapper H salt A pk) ()).map Prod.fst
    let tcr := (target keys A).eval.bind fun state => salt.eval.bind fun r =>
      ((collide H sign A state r).eval.map (hit H r state.1))
    (game.map (accepted H V)) true ≤ (sig.map (freshDigest H V)) true + tcr true := by
  exact Foundations.EnhancedDigestGame.advantage H V salt keys sign A
