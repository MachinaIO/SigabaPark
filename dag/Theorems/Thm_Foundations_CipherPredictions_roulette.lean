import Definitions.Def_Foundations_CipherPredictions

open Foundations SigabaNeo Cslib.Probability.PMF CipherPredictions

theorem Foundations.CipherPredictions.roulette (p : Cipher.Params) (impl : Impl Cipher.sig)
    (encode : Fin 37 → List Bool) (bet : List Bool → PMF (Fin 4)) :
    let game := wager p impl encode bet wins
    let realP := (game PMF.pure true).toReal
    let idealP := (game (fun _ => PMF.pure 0) true).toReal
    idealP = 18/37 ∧ realP-18/37 ≤ |realP-idealP| := by
  sorry
