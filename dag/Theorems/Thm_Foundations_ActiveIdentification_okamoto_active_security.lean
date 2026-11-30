import Definitions.Def_Foundations_ActiveIdentification

open Cslib Cslib.Probability Foundations.SigmaCompose Foundations.SigmaProbe Foundations.ActiveIdentification Foundations.SigmaImpersonation Foundations
variable {C X Y T Z R S : Type} [Fintype C] [DecidableEq C]
variable {q : ℕ} [Fact q.Prime] {G : Type} [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G] [Nonempty C] (ι : C ↪ ZMod q) (g : G)

/-- Theorem 19.23. The discrete-log inverter on a uniform group challenge succeeds with probability at least the rewinding bound times one minus the inverse group order. -/
theorem Foundations.ActiveIdentification.okamoto_active_security [Fintype G] (gen : Function.Bijective (fun a : ZMod q => a • g))
    (A : OkamotoActive.Attack C G S q) (n : ℕ) (rng : G × G → PMF R)
    (D : G × G → R → List (Session C G (OkamotoActive.W q)) → PMF S) (single : ∀ y s,Legal (D y s)) :
    let P := OkamotoActive.protocol ι g
    let probe := output P n rng D
    let ε := (Forking.accept ((Probability.PMF.uniformOfFintype (ZMod q)).bind (OkamotoActive.coins g probe))
      (run P A) true).toReal
    (ε^2-ε/Fintype.card C)*(1-1/(q:ℝ)) ≤
      (((Probability.PMF.uniformOfFintype G).bind fun h =>
        (OkamotoActive.inverter ι g A probe h).map fun o => o.any fun d => decide (d • g=h)) true).toReal := by
  sorry
