import Definitions.Def_Foundations_AssociatedEtMForge
import Definitions.Def_Foundations_NonceCipher

namespace Foundations.AssociatedEtMScore
open SigabaNeo AssociatedEtMForge

noncomputable def decrypt (E : NonceCipher.Params) (I : Impl NonceCipher.sig)
    (M : NonceMAC.Params) (J : Impl NonceMAC.sig) (ke km : W) (r : Entry) : PMF (W × W) :=
  (NonceMAC.accepts M J km (signed r).1 r.t r.nonce).bind fun b =>
    if b then (NonceCipher.dec E I ke r.c r.nonce).map (fun m => ([true],m)) else PMF.pure ([],[])

theorem score (p : AEAD.Params) (A : Impl AEAD.sig) (E : NonceCipher.Params)
    (I : Impl NonceCipher.sig) (M : NonceMAC.Params) (J : Impl NonceMAC.sig)
    (k ke km : W) (r : Entry) (rs : List Entry) (hN : p.nonceLen = M.nonceLen)
    (hm : NonceMAC.IsMsg M (signed r).1)
    (hD : AEAD.dec p A k (cipher r).1 r.d r.nonce = decrypt E I M J ke km r) :
    prob (AEAD.ciWin p A k (rs.map cipher) (word (cipher r))) (· = true) ≤
    prob (NonceMAC.forgeryWins M J km (rs.reverse.map signed) (word (signed r))) (· = true) := by
  have hc : decodeArgs 3 (word (cipher r)) = some [(cipher r).1,r.d,r.nonce] :=
    CPACipher.decodeArgs_encodeTuple [(cipher r).1,r.d,r.nonce]
  have hs : decodeArgs 3 (word (signed r)) = some [(signed r).1,r.t,r.nonce] :=
    CPACipher.decodeArgs_encodeTuple [(signed r).1,r.t,r.nonce]
  unfold AEAD.ciWin NonceMAC.forgeryWins
  rw [hc,hs]
  change prob (if AEAD.IsAD p r.d ∧ r.nonce.length = p.nonceLen ∧ cipher r ∉ rs.map cipher then
    (AEAD.dec p A k (cipher r).1 r.d r.nonce).map _ else PMF.pure false) _ ≤
    prob (if NonceMAC.IsMsg M (signed r).1 ∧ NonceMAC.IsNonce M r.nonce ∧ signed r ∉ rs.reverse.map signed
      then NonceMAC.accepts M J km (signed r).1 r.t r.nonce else PMF.pure false) _
  split_ifs with h₁ h₂ h₃
  · rw [hD,decrypt,PMF.map_bind]
    apply HashSign.prob_bind_le _ _ _ _ ?_
    intro b _ z hz he
    cases b
    · subst z
      simp [AE.Accepts] at hz
    · rfl
  · exact False.elim (h₂ ⟨hm,h₁.2.1.trans hN,(fresh rs r).mp h₁.2.2⟩)
  · unfold prob
    rw [PMF.toOuterMeasure_pure_apply]
    simp
  · exact le_rfl

end Foundations.AssociatedEtMScore
