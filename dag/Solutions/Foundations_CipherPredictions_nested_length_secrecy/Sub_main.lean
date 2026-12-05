import Definitions.Def_Foundations_CipherPredictions

open Foundations SigabaNeo Cslib.Probability.PMF CipherPredictions

theorem solution (p : Cipher.Params) (im : Impl Cipher.sig)
    (hs : ∀ u v, Cipher.IsMsg p u → Cipher.IsMsg p v → u.length = v.length →
      Cipher.cipherLaw p im u = Cipher.cipherLaw p im v)
    (known : PMF (List (List Bool) × List (List Bool))) (m₀ m₁ : List Bool)
    (legal : ∀ ks ∈ known.support, ∀ x ∈ (layers p im ks.1 m₀).support,
      ∀ y ∈ (layers p im ks.1 m₁).support,
        Cipher.IsMsg p x ∧ Cipher.IsMsg p y ∧ x.length = y.length) :
    let view := fun m => known.bind fun ks => (uniformWord p.keyLen).bind fun k =>
      (layers p im (ks.1 ++ k :: ks.2) m).map (fun c => (ks,c))
    view m₀ = view m₁ := by
  intro view
  apply bind_congr_on_support
  intro ks hks
  let after := fun c => (layers p im ks.2 c).map (fun o => (ks,o))
  have nest (m : List Bool) :
      ((uniformWord p.keyLen).bind fun k =>
        (layers p im (ks.1 ++ k :: ks.2) m).map fun c => (ks,c)) =
      ((layers p im ks.1 m).bind fun u => (Cipher.cipherLaw p im u).bind after) := by
    simp only [layers_append,layers,PMF.map_bind]
    rw [PMF.bind_comm]
    simp [Cipher.cipherLaw,after,PMF.bind_bind]
  rw [nest,nest]
  let l := layers p im ks.1 m₀
  let r := layers p im ks.1 m₁
  let F := fun x => (Cipher.cipherLaw p im x).bind after
  change l.bind F = r.bind F
  calc
    l.bind F = l.bind (fun _ => r.bind F) := by
      apply bind_congr_on_support
      intro x hx
      conv_lhs => rw [← PMF.bind_const r (F x)]
      apply bind_congr_on_support
      intro y hy
      obtain ⟨hx,hy,hl⟩ := legal ks hks x hx y hy
      simp only [F,hs x y hx hy hl]
    _ = _ := PMF.bind_const ..
