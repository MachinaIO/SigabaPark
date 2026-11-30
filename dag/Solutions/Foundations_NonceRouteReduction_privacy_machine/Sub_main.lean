import Definitions.Def_Foundations_NonceRouteReduction

open SigabaNeo Foundations Foundations.NonceSealImpl Foundations.NonceRouteReduction

theorem solution (s : ℕ) (E : NonceCipher.Params) (I : Impl NonceCipher.sig)
    (M : NonceMAC.Params) (J : Impl NonceMAC.sig) (ad : Finset ℕ) (A : Machine 1) :
    let p := params s E M ad
    let R := (I.machine NonceCipher.Alg.enc).time
    (∀ b, AEAD.cpaExp p (impl p E I M J) b A =
      (uniformWord M.keyLen).bind fun km => NonceCipher.ncpaExp E I b (adversary p R M J km A)) ∧
    ∀ km, km.length=M.keyLen → (adversary p R M J km A).cost ≤ loss p A.time R M J*A.cost := by
  exact ⟨averaged s E I M J ad A, fun k hk => cost _ _ _ _ k A hk⟩
