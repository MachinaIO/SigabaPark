import Definitions.Def_Foundations_ThresholdElGamalFull

open Foundations.ThresholdElGamalFull Cslib Cslib.Crypto.Protocols.SecretSharing

theorem solution {q N : ℕ} [Fact q.Prime] {G Msg Ct Key : Type} [CommGroup G]
    (p : Shamir.Params (ZMod q) (Fin N)) (c : Cipher G Msg Ct Key) (g : G) (hg : g^q=1)
    (hC : ∀ k m, ∀ e ∈ (ProbComp.eval (c.encrypt k m)).support, c.decrypt k e=m)
    (J : Finset (Fin N)) (hJ : p.threshold<J.card) (a β : ZMod q) (r : Shamir.Randomness p) (m : Msg)
    (ct : G × Ct) (hct : ct ∈ (ProbComp.eval (ciphertext c g (power g a) m β)).support) :
    combine p c J ct (fun j => decryptShare ct.1 (Shamir.share p r a j)) = m := by
  exact correct p c g hg hC J hJ a β r m ct hct
