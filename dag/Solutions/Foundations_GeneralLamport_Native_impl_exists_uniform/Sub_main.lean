import Definitions.Def_Foundations_GeneralLamportNative

open SigabaNeo Foundations Foundations.GeneralLamport.Native

theorem solution :
    ∃ C d : ℕ, ∀ a : Config, ∃ I : Impl Signature.sig,
      Signature.keyGen a.q I=(uniformWord a.p.keyLen).map (fun k => (a.publicKey k,k)) ∧
      (∀ k m : W,k.length=a.p.keyLen → Signature.IsMsg a.q m →
        Signature.sign a.q I k m=PMF.pure (a.signature k m)) ∧
      (∀ (m σ : W) (ys : List W),Signature.IsMsg a.q m → ys.length=a.ids.length →
        (∀ y∈ys,y.length=a.p.outLen) → Signature.verify a.q I (encodeTuple ys) m σ=
          PMF.pure (Verify.verdict a.p.outLen a.f (a.targets ys m) σ)) ∧
      Signature.Correct a.q I ∧ Signature.cost I≤C*(a.resources.size+1)^d := by
  obtain ⟨C,d,h⟩ := uniform
  exact ⟨C,d,fun a => ⟨a.impl,a.keyGen,a.sign,a.verify,a.correct,h a⟩⟩
