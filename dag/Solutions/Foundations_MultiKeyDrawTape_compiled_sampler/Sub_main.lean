import Definitions.Def_Foundations_MultiKeyDrawTape

open Foundations Foundations.MultiKeyDrawTape SigabaNeo Cslib

theorem solution (p : Cipher.Params) (I : Impl Cipher.sig) :
    (machine p I).cost ≤ budget p (I.machine Cipher.Alg.enc).cost ∧
    ∀ m, Cipher.IsMsg p m → (machine p I).run (encodeTuple [m]) = Cipher.cipherLaw p I m := by
  exact ⟨cost p I,law p I⟩
