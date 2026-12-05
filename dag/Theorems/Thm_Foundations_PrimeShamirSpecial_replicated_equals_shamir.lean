import Definitions.Def_Foundations_PrimeShamirSpecial

open Foundations Foundations.PrimeShamirSpecial Cslib.Crypto.Protocols.SecretSharing

theorem Foundations.PrimeShamirSpecial.replicated_equals_shamir {q : ℕ} [Fact q.Prime] (n : ℕ) (hq : n+1<q)
    (r : Shamir.Randomness (PrimeShamir.params (t := 1) (by decide) (Nat.succ_le_succ (Nat.zero_le n)) hq))
    (a : ZMod q) : (PrimeShamir.scheme (t := 1) (by decide) (Nat.succ_le_succ (Nat.zero_le n)) hq).share r a =
      (replicated n).share () a := by
  sorry
