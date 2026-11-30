import Definitions.Def_Foundations_Impl_RSAHashCarry

open SigabaNeo Foundations Foundations.RSAHashReduction Foundations.RSAHashCarry

theorem Foundations.RSAHashCarry.format_challenge (rp : RSA.Params) (B sec : ℕ) :
    Pre rp B sec (outCap (target rp B sec) (2*rp.primeBits))
      (mach (source rp) (target rp B sec) (2*rp.primeBits)) := by
  sorry
