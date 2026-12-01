import Definitions.Def_Foundations_PolynomialDBDHGame
/-! # Advantage conversion on the certified DBDH word distributions
Each semantic distinguisher uses one of the two challenge branches; at least
one has half the message-distinguishing gap. -/
namespace Foundations.PairingFEAdvantage
open Cslib Pairing PairingFunctionalEvaluation AttributeDBDHKeys
variable (P : Certified.Params)
noncomputable def realWords := (bdhSample P.val).map (fun (w,z) => w++z)
noncomputable def rate {α : Type} (μ : PMF α) (D : α → PMF Bool) := (μ.bind D true).toReal
noncomputable def gap (D : List Bool → PMF Bool) := |rate (realWords P) D-rate (dbdhIdeal P.val) D|
theorem eitherBranch (D : Bool → List Bool → PMF Bool) (G : Bool → PMF Bool)
    (real : ∀ b,(realWords P).bind (D b)=G b) (ideal : (dbdhIdeal P.val).bind (D false)=(dbdhIdeal P.val).bind (D true)) :
    ∃ b : Bool,|(G false true).toReal-(G true true).toReal|≤2*gap P (D b) := by
  let u := rate (dbdhIdeal P.val) (D false)
  have hu : rate (dbdhIdeal P.val) (D true)=u := congrArg (fun μ : PMF Bool => (μ true).toReal) ideal.symm
  have t (b : Bool) : rate (realWords P) (D b)=(G b true).toReal := congrArg (fun μ : PMF Bool => (μ true).toReal) (real b)
  have h := abs_add_le ((G false true).toReal-u) (u-(G true true).toReal)
  rw [sub_add_sub_cancel,abs_sub_comm u] at h
  by_cases le : |(G false true).toReal-u|≤|(G true true).toReal-u|
  · refine ⟨true,?_⟩
    rw [gap,t,hu]
    linarith
  · refine ⟨false,?_⟩
    rw [gap,t]
    change _≤2*|(G false true).toReal-u|
    linarith
theorem attribute_gap_bound {I : Type} [Fintype I] [DecidableEq I] (S : I → Bool) (A : AttributeDBDHGame.Adversary (I:=I) P) :
    ∃ b : Bool,|((AttributeDBDHReduction.actual P S A false) true).toReal-((AttributeDBDHReduction.actual P S A true) true).toReal|
      ≤2*gap P (AttributeDBDHReduction.reader P S A b) :=
  eitherBranch P _ _ (AttributeDBDHReduction.real_law P S A) (AttributeDBDHReduction.random_law P S A)
open PolynomialDBDHCipher PolynomialDBDHGame
def features {J I : Type} (monomials : I → List J) (x : J → F P) := fun i => ((monomials i).map x).prod
noncomputable def polyGame {J I : Type} [Fintype I] (monomials : I → List J) (x y : J → F P)
    (A : Client (I:=I) P) (b : Bool) := (uniform P).bind
  (game P (features P monomials x) (features P monomials y) (features P monomials (if b then y else x)) A)
theorem polynomial {J I : Type} [Fintype I] (monomials : I → List J) (x y : J → F P)
    (A : Client (I:=I) P) :
    ∃ b : Bool,|((polyGame P monomials x y A false) true).toReal-((polyGame P monomials x y A true) true).toReal| ≤
      2*gap P (reader P (features P monomials x) (features P monomials y) (features P monomials (if b then y else x)) A) := by
  apply eitherBranch
  · intro b;exact real_word_law P _ _ _ A
  · exact ideal_word_law P _ _ A
end Foundations.PairingFEAdvantage
