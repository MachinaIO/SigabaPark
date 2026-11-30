import Definitions.Def_Foundations_ShannonSecrecy

open SigabaNeo Foundations Foundations.ShannonSecrecy

theorem Foundations.ShannonSecrecy.predicate_tests (p : Cipher.Params) (I : Impl Cipher.sig) :
    Cipher.PerfectlySecure p I ↔ ∀ m n, Cipher.IsMsg p m → Cipher.IsMsg p n →
      ∀ S : Set (List Bool), (Cipher.cipherLaw p I m).toOuterMeasure S =
        (Cipher.cipherLaw p I n).toOuterMeasure S := by
  sorry
