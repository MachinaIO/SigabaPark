import Definitions.Def_Foundations_ProximityServerOracle

open Foundations SigabaNeo Cslib Foundations.ProximityServerOracle Foundations.ProximityComparison Cslib.Probability.PMF

theorem solution {L K : Type} [Fintype L] [DecidableEq L] (P t : ℕ) [Fact P.Prime]
    (keys : PMF K) (F : K → L → ZMod P × ZMod P) (cnt : Fin t → ℕ) (e : Fin t ↪ L)
    (a b : Fin t → ZMod P) :
    (∀ r, OracleComp.IsCostBounded (fun _ : L => 1) (program cnt e a b r) t) ∧
    ((keys.map F).bind (wrapper cnt e a b) = keys.bind (fun k =>
      (uniformOfFintype (Fin t → ZMod P)).map (fun r => view cnt a b r (F k ∘ e)))) ∧
    ((uniformOfFintype (L → ZMod P × ZMod P)).bind (wrapper cnt e a b) =
      (uniformOfFintype (Fin t → Coins P)).map (publish cnt)) := by
  exact ProximityServerOracle.server_reduction P t keys F cnt e a b
