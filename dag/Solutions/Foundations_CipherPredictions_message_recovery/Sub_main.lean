import Definitions.Def_Foundations_CipherPredictions

open Foundations SigabaNeo Cslib.Probability.PMF CipherPredictions

theorem solution {M : Type} [Fintype M] [Nonempty M] [DecidableEq M] (p : Cipher.Params) (impl : Impl Cipher.sig)
    (encode : M → List Bool) (recover : List Bool → PMF M) :
    let game := wager p impl encode recover (fun m g => decide (g=m))
    let realP := (game PMF.pure true).toReal
    let idealP := (game (fun _ => uniformOfFintype M) true).toReal
    idealP = 1/(Fintype.card M : ℝ) ∧ realP-1/(Fintype.card M : ℝ) ≤ |realP-idealP| := by
  dsimp only
  have h := independent p impl encode recover (fun m g => decide (g=m))
    (uniformOfFintype M) _ (fun g => uniformOfFintype_bind_decide_eq_apply_true g)
  rw [h]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_natCast,one_div]
  exact ⟨trivial,le_abs_self _⟩
