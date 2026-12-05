import Definitions.Def_Foundations_CipherPredictions

open Foundations SigabaNeo Cslib.Probability.PMF CipherPredictions

theorem Foundations.CipherPredictions.nested_length_secrecy (p : Cipher.Params) (im : Impl Cipher.sig)
    (hs : ∀ u v, Cipher.IsMsg p u → Cipher.IsMsg p v → u.length = v.length →
      Cipher.cipherLaw p im u = Cipher.cipherLaw p im v)
    (known : PMF (List (List Bool) × List (List Bool))) (m₀ m₁ : List Bool)
    (legal : ∀ ks ∈ known.support, ∀ x ∈ (layers p im ks.1 m₀).support,
      ∀ y ∈ (layers p im ks.1 m₁).support,
        Cipher.IsMsg p x ∧ Cipher.IsMsg p y ∧ x.length = y.length) :
    let view := fun m => known.bind fun ks => (uniformWord p.keyLen).bind fun k =>
      (layers p im (ks.1 ++ k :: ks.2) m).map (fun c => (ks,c))
    view m₀ = view m₁ := by
  sorry
