import Definitions.Def_Foundations_IteratedHashSuffix

open SigabaNeo Cslib Foundations Foundations.PrefixFreePRF Foundations.HashExtensionPair Foundations.HashExtensionBlock Foundations.CommonSuffixMixture

theorem solution {M : Type} [Fintype M] [DecidableEq M]
    (p : PRF.Params) (ell bits : ℕ) (F : List Bool → List Bool → List Bool) (f I : Impl PRF.sig)
    (compute : NMAC.Computes p f F) (wf : PRF.WellFormed p f) (same : p.outLen=p.keyLen)
    (law : NMAC.IsCascade p (ell+1) bits F I) (hs : PrefixFreeSecure (NMAC.cascadeParams p (ell+1) bits) I)
    (msg : M ↪ Msg) (valid : ∀ a,IsInput (NMAC.cascadeParams p ell bits) (msg a))
    (Q : ℕ) (space : ell*Q<2^p.inLen) (D : PMF (Batch M Q)) :
    let c := NMAC.cascadeParams p (ell+1) bits
    prob (D.bind (fun b => (uniformWord c.keyLen).map fun k => decide
      (¬Function.Injective (value c I k ∘ (b.2.trans msg))))) (·=true) ≤ error c msg Q := by
  apply CommonSuffixMixture.mixed _ I (NMAC.wellFormed_of_isCascade p _ bits f F compute wf same I law)
    hs (IteratedHashSuffix.extension_law p _ bits F I law) msg _ ell Q (fun a => (valid a).1) space D
  intro a
  exact ⟨⟨Nat.le.step (valid a).1,(valid a).2⟩,Nat.lt_succ_of_le (valid a).1⟩
