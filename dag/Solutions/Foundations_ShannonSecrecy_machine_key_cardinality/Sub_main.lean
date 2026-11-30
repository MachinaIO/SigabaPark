import Definitions.Def_Foundations_ShannonSecrecy

open SigabaNeo Foundations Foundations.ShannonSecrecy

theorem solution (p : Cipher.Params) (I : Impl Cipher.sig)
    (hc : Cipher.Correct p I) (hs : Cipher.PerfectlySecure p I) (S : Finset (List Bool))
    (valid : ∀ m ∈ S, Cipher.IsMsg p m) : S.card ≤ 2 ^ p.keyLen := by
  exact machine_key_bound p I hc hs S valid
