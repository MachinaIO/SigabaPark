import Definitions.Def_Foundations_CMACPairCount

set_option maxHeartbeats 1200000
set_option maxRecDepth 2000
open Foundations
open Cslib SigabaNeo Crypto EncodedPRF PrefixCBCExpansion HashComposeTrace CMACSeedTranscript
open CMACIdealAddresses (Input addresses clash)
open Foundations.CMACPairCount

theorem solution {n T : ℕ} (hn : 0<n) (r : List Bool) (a : Tree (Relay.WordLe T) (Block n)) (Q : ℕ)
    (limit : ∀ f,(transcript f a).2.length≤Q) :
    let I := (Probability.PMF.uniformOfFintype (Input T → Block n)).map (fun f => record f (trial a))
    prob I (bad hn r)≤((Q+1).choose 2 : ℝ)*((peak T hn r:ℝ)/2^n) := by
  exact Foundations.CMACPairCount.risk hn r a Q limit
