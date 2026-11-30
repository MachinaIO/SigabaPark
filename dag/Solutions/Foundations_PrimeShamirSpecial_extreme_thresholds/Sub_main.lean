import Definitions.Def_Foundations_PrimeShamirSpecial

open Foundations.PrimeShamirSpecial Cslib.Crypto.Protocols.SecretSharing

theorem solution {q : ℕ} [Fact q.Prime] (n : ℕ) :
    let A := additive (q := q) n
    let R := replicated (q := q) n
    (∀ r a, A.reconstruct Finset.univ (A.view Finset.univ r a)=a) ∧
    (∀ J ≠ Finset.univ, ∀ a b, viewDistOf A.gen A.share J a = viewDistOf A.gen A.share J b) ∧
    (∀ r a J, J.Nonempty → R.reconstruct J (R.view J r a)=a) ∧
    (∀ a b, viewDistOf R.gen R.share ∅ a = viewDistOf R.gen R.share ∅ b) := by
  exact ⟨fun r a => (additive n).correct r a _ rfl,(additive n).view_indist,
    (replicated n).correct,(replicated n).view_indist ∅ (by simp [replicated])⟩
