import Definitions.Def_Foundations_NonceSealIntegrity

open SigabaNeo Foundations Foundations.NonceSealImpl Foundations.AssociatedEtMForge

theorem solution (s : ℕ) (E : NonceCipher.Params) (I : Impl NonceCipher.sig) (M : NonceMAC.Params)
    (J : Impl NonceMAC.sig) (ad : Finset ℕ) (ke km : W) (he : ke.length=E.keyLen) (hk : km.length=M.keyLen)
    (hn : E.nonceLen=M.nonceLen) (A : Machine 1) (rs : List Entry) (r : Entry)
    (hm : NonceMAC.IsMsg M (signed r).1) :
    let p := params s E M ad
    (A.runWith (AssociatedEtMHost.localCI p E I M J ke km) (AEAD.paramsWord p) []).map (fun z => (z.1,z.2.map cipher)) =
      A.runWith (AEAD.ciOracle p (impl p E I M J) (ke++km)) (AEAD.paramsWord p) [] ∧
    prob (AEAD.ciWin p (impl p E I M J) (ke++km) (rs.map cipher) (word (cipher r))) (·=true) ≤
      prob (NonceMAC.forgeryWins M J km (rs.reverse.map signed) (word (signed r))) (·=true) := by
  exact ⟨NonceSealIntegrity.history s E I M J ad ke km he hk A,NonceSealIntegrity.score s E I M J ad ke km he hn rs r hm⟩
