import Definitions.Def_Foundations_CipherPredictions

open Foundations SigabaNeo Cslib.Probability.PMF CipherPredictions

theorem solution (p : Cipher.Params) (impl : Impl Cipher.sig)
    (L : ℕ) (predict : List Bool → PMF Bool) :
    let enc := fun m : Bool × (Fin L → Bool) => m.1 :: List.ofFn m.2
    let game := wager p impl enc predict (fun m b => decide (b = parity m))
    let a := game PMF.pure
    let b := game (fun m => PMF.pure (flip m))
    |(a true).toReal - (b true).toReal| = 2 * |(a true).toReal - 1/2| := by
  intro enc game a b
  let U := uniformOfFintype (Bool × (Fin L → Bool))
  have swap : U.map flip = U := uniformOfFintype_map_equiv flip
  have dual : b = a.map Bool.not := by
    change (U.bind _) = (U.bind _).map _
    conv_lhs => rw [← swap, PMF.bind_map]
    rw [PMF.map_bind]
    congr 1
    funext x
    simp only [PMF.pure_bind,flip.apply_symm_apply, PMF.map_comp]
    have invol : flip (flip x) = x := flip.left_inv x
    simp only [Function.comp_apply,invol,parity_flip]
    congr 1
    funext z
    cases h : parity x <;> cases z <;> rfl
  have mass : a.map Bool.not true = a false := map_apply_of_injective a (by intro x y h; cases x <;> cases y <;> simp_all) false
  rw [dual,mass]
  have h := toReal_true_add_toReal_false a
  rw [show (a true).toReal - (a false).toReal = 2*((a true).toReal-1/2) by linarith,abs_mul]
  norm_num
