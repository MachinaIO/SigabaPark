import Definitions.Def_Foundations_GaloisConcreteField

open Foundations
open Polynomial Cslib GaloisPolynomial GaloisFieldCertificate
open Foundations.GaloisConcreteField

theorem solution : Irreducible modulus ∧ Fintype.card R = 2^128 := by
  exact ⟨GaloisConcreteField.irreducible,GaloisConcreteField.card⟩
