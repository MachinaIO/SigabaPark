import Definitions.Def_Foundations_QuadraticPairingFE

open Foundations Foundations.QuadraticPairingFE
open Pairing PairingFunctionalEvaluation
variable (P : Certified.Params)
local instance : Fact P.val.q.Prime := ⟨(Params.primes_of_check P.property.1).2⟩

theorem Foundations.QuadraticPairingFE.quadratic_decryption {ι : Type} (w : Basis (F P)) (hw : det P w≠0) (g : F P) (s t x y : ι → F P)
    (rows : List (ι × ι)) (f : ι × ι → F P) :
    decrypt P (ciphertext P w g s t x y) rows f (functionalKey P rows f s t)=target P (form P rows f x y) := by
  sorry
