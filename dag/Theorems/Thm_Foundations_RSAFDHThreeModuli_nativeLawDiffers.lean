import Definitions.Def_Foundations_RSAFDHThreeModuli

open Foundations SigabaNeo Cslib RSAFDHThreeModuli

/-- With five-bit primes and exponent three, the ideal RSA law gives each of the three distinct moduli probability one third. No decoding of any fixed-clock fair-bit machine produces that law. -/
theorem Foundations.RSAFDHThreeModuli.nativeLawDiffers (M : Machine) (x : List Bool) (read : List Bool → ℕ) :
    (∀ m ∈ moduli, (ideal.toOuterMeasure {m}).toReal=1/3) ∧
      (M.run x).map read ≠ ideal := by sorry
