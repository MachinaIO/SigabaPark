import Definitions.Def_Foundations_SigmaCoinDenominator
import Definitions.Def_Foundations_ElGamalStatementSigma

/-! # A public ternary marginal of the equal-plaintext protocol

For Example 20.2 take the additive group of the field with three elements and
generator one. Even the public first coordinate of an honest transcript is
uniform over three values, independently of the secret opening. -/
namespace Foundations.SigmaTernaryView
open Cslib SigabaNeo Crypto.Protocols.SigmaProtocol

abbrev F := ZMod 3
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

noncomputable def transcript : PMF ((F × F) × F) :=
  (ElGamalStatementSigma.cp (1:F) (Function.Embedding.refl F)).view 0 (0,0,0) 0

theorem first : transcript.map (fun z => z.1.1) = Probability.PMF.uniformOfFintype F := by
  unfold transcript SigmaCompose.Protocol.view ElGamalStatementSigma.cp RepeatedID.liftProtocol
  simp only [chaumPedersen,linear,PMF.map_comp,Function.comp_def]
  convert PMF.map_id (Probability.PMF.uniformOfFintype F) using 1
  congr 1; funext r; simp

theorem impossible (M : Machine) (x : List Bool) (read : List Bool → (F × F) × F) :
    (M.run x).map read ≠ transcript := by
  intro h
  have eq := congrArg (PMF.map (fun z : (F × F) × F => z.1.1)) h
  rw [PMF.map_comp,first] at eq
  have hd := SigmaCoinDenominator.divisor M x _ eq
  rw [ZMod.card] at hd
  exact (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hd)

end Foundations.SigmaTernaryView
