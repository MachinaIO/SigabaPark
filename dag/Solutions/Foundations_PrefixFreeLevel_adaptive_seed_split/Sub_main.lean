import Definitions.Def_Foundations_PrefixFreeLevel

open Foundations SigabaNeo Cslib Foundations.PrefixFreeLevel Cslib.Probability.PMF

theorem solution (ell n j q : ℕ) (f : List Bool → List Bool) (ask : Ask ell)
    (legal : ∀ (b : Bool) (s : Table ell n), Free (trace ask (answer f j b s) q)) :
    (uniformOfFintype (Table ell n)).map (fun s => trace ask (answer f j false s) q) =
    (uniformOfFintype (Table ell n)).map (fun s => trace ask (answer f j true s) q) := by
  exact PrefixFreeLevel.split_law ell n j q f ask legal
