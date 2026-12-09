import Definitions.Def_Foundations_CipherPredictions

open Foundations SigabaNeo Cslib.Probability.PMF CipherPredictions

theorem Foundations.CipherPredictions.parity_gap (p : Cipher.Params) (impl : Impl Cipher.sig)
    (L : ℕ) (predict : List Bool → PMF Bool) :
    let enc := fun m : Bool × (Fin L → Bool) => m.1 :: List.ofFn m.2
    let game := wager p impl enc predict (fun m b => decide (b = parity m))
    let a := game PMF.pure
    let b := game (fun m => PMF.pure (flip m))
    |(a true).toReal - (b true).toReal| = 2 * |(a true).toReal - 1/2| := by
  sorry
