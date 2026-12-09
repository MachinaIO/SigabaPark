import Definitions.Def_Foundations_PrimeShamir

open Foundations.PrimeShamir Cslib.Crypto.Protocols.SecretSharing

theorem solution {q N t : ℕ} [Fact q.Prime] (ht : 0<t) (hN : t≤N) (hq : N<q) :
    let S := scheme ht hN hq
    (∀ r a J, t≤J.card → S.reconstruct J (S.view J r a)=a) ∧
    (∀ J : Finset (Fin N), J.card<t → ∀ a b : ZMod q,
      viewDistOf S.gen S.share J a = viewDistOf S.gen S.share J b) := by
  dsimp only
  refine ⟨fun r a J h => (scheme ht hN hq).correct r a J ((authorized ht hN hq J).2 h),?_⟩
  intro J hj
  exact (scheme ht hN hq).view_indist J (fun h => (Nat.not_le_of_gt hj) ((authorized ht hN hq J).1 h))
