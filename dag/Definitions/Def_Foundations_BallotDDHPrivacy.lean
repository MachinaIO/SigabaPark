import Definitions.Def_Foundations_BallotOraclePrivacy

/-! Semantic privacy of an augmented ElGamal ciphertext. Each of the two DDH
tests simulates a compact bit proof on its input tuple and supplies the entire
updated random-oracle cache to the original observer. -/
namespace Foundations.BallotDDHPrivacy
open Cslib Probability Probability.PMF ElGamalStatementSigma
open BallotProofCompression BallotProofGeneration
open scoped ENNReal
variable {q : ℕ} [Fact q.Prime] {G C : Type} [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G] [Fintype G]
    [AddCommGroup C] [Fintype C] [DecidableEq C]
abbrev Observer (G C : Type) (q : ℕ) := Cipher G → Ticket C q × Log G C → PMF Bool

noncomputable def ballot (g : G) (ι : C ↪ ZMod q) (s : Log G C) (A : Observer G C q) (b : Bool) :=
  (uniformOfFintype (ZMod q)).bind fun a => (uniformOfFintype (ZMod q)).bind fun r =>
    (BallotOraclePrivacy.real g ι (a • g) r b s).bind (A (encrypt g (a • g) r b))

noncomputable def test (g : G) (ι : C ↪ ZMod q) (s : Log G C) (A : Observer G C q)
    (b : Bool) (key u v : G) :=
  let y : Cipher G := (key,u,v + if b then g else 0)
  (simulated g ι y s).bind (A y)

noncomputable def dh (g : G) (D : G → G → G → PMF Bool) :=
  (uniformOfFintype (ZMod q)).bind fun a => (uniformOfFintype (ZMod q)).bind fun r =>
    D (a • g) (r • g) (r • (a • g))

noncomputable def random (q : ℕ) [Fact q.Prime] {G : Type} [AddCommGroup G] [Module (ZMod q) G]
    [Fintype G] (g : G) (D : G → G → G → PMF Bool) :=
  (uniformOfFintype (ZMod q)).bind fun a => (uniformOfFintype (ZMod q)).bind fun r =>
    (uniformOfFintype G).bind (D (a • g) (r • g))

theorem same (g : G) (ι : C ↪ ZMod q) (s : Log G C) (A : Observer G C q) :
    random q g (test g ι s A false)=random q g (test g ι s A true) := by
  unfold random
  apply congrArg (PMF.bind _);funext a
  apply congrArg (PMF.bind _);funext r
  let observe := fun z : G => (simulated g ι (a • g,r • g,z) s).bind (A (a • g,r • g,z))
  change (uniformOfFintype G).bind (fun z => observe (z+0))=(uniformOfFintype G).bind (fun z => observe (z+g))
  simp only [add_zero]
  conv_lhs => rw [←uniformOfFintype_map_equiv (Equiv.addRight g),PMF.bind_map]
  rfl

theorem close (g : G) (ι : C ↪ ZMod q) (inj : Function.Injective (fun z : ZMod q => z • g))
    (s : Log G C) (A : Observer G C q) (ε : Bool → ℝ≥0∞)
    (ddh : ∀ b,CloseTo (dh (q:=q) g (test g ι s A b))
        (random q g (test g ι s A b)) (ε b)) :
    CloseTo (ballot g ι s A false) (ballot g ι s A true)
      (2*(s.length*(q : ℝ≥0∞)⁻¹)+ε false+ε true) := by
  have h (b : Bool) : CloseTo (ballot g ι s A b) (dh (q:=q) g (test g ι s A b)) (s.length*(q : ℝ≥0∞)⁻¹) := by
    apply CloseTo.bind_right
    intro a _
    apply CloseTo.bind_right
    intro r _
    exact (BallotOraclePrivacy.privacy g ι inj (a • g) r b s).bind_left _
  have step := (h false).trans (ddh false)
  rw [same g ι s A] at step
  exact (step.trans ((ddh true).symm.trans (h true).symm)).mono (by apply le_of_eq;rw [two_mul];ac_rfl)

end Foundations.BallotDDHPrivacy
