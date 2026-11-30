import Definitions.Def_Foundations_PrimeShamir

open Foundations.PrimeShamir Cslib.Crypto.Protocols.SecretSharing

theorem Foundations.PrimeShamir.prime_field_spec {q N t : ℕ} [Fact q.Prime] (ht : 0<t) (hN : t≤N) (hq : N<q) :
    let S := scheme ht hN hq
    (∀ r a J, t≤J.card → S.reconstruct J (S.view J r a)=a) ∧
    (∀ J : Finset (Fin N), J.card<t → ∀ a b : ZMod q,
      viewDistOf S.gen S.share J a = viewDistOf S.gen S.share J b) := by
  sorry
