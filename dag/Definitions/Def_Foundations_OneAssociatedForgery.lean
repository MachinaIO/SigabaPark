import Definitions.Def_Foundations_OneAssociatedCandidate
import Definitions.Def_Foundations_OneAssociatedGame
import Definitions.Def_Foundations_Impl_EtM

/-! Theorem 9.5. At a canonical, fresh decryption query, every admitted
plaintext implies a valid MAC forgery for the same key and signing history. -/
namespace Foundations.OneAssociatedForgery
open SigabaNeo OneAssociatedCandidate
open scoped ENNReal

noncomputable def queryWin (p : OneAssociatedGame.Params) (E : Impl Cipher.sig)
    (M : Impl MAC.sig) (k : W × W) (rs : List Entry) (q : W) :=
  ((OneAssociatedGame.oracle p E M false k (1,q) (rs.map cipher)).map
    (fun z => AuthenticatedRejection.validReply (1,q) z.1)) true

theorem decrypt_le (p : OneAssociatedGame.Params) (E : Impl Cipher.sig)
    (M : Impl MAC.sig) (k : W × W) (r : Entry) :
    ((OneAssociatedGame.decrypt p E M k (encodeTuple [r.c,r.t]) r.d).map
      (fun w => AuthenticatedRejection.validReply (1,cipher r) w)) true ≤
      MAC.accepts p.mac M k.2 (encodeTuple [r.c,r.d]) r.t true := by
  unfold OneAssociatedGame.decrypt
  rw [EtM.decodeArgs_pair,PMF.map_bind]
  let mu := MAC.accepts p.mac M k.2 (encodeTuple [r.c,r.d]) r.t
  change (mu.bind _) true ≤ mu true
  conv_rhs => rw [← PMF.bind_pure mu]
  apply EtM.bind_apply_le
  intro ok _
  cases ok
  · simp [PMF.pure_map,AuthenticatedRejection.validReply]
  · simp only [PMF.pure_apply_self]
    exact PMF.coe_le_one _ _

theorem dominates (p : OneAssociatedGame.Params) (E : Impl Cipher.sig)
    (M : Impl MAC.sig) (k : W × W) (rs : List Entry) (r : Entry)
    (hm : MAC.IsMsg p.mac (signed r).1) :
    queryWin p E M k rs (cipher r) ≤
      MAC.forgeryWins p.mac M k.2 (rs.reverse.map signed) (word (signed r)) true := by
  unfold queryWin OneAssociatedGame.oracle
  simp only [show (1 : Fin 2) ≠ 0 by decide,if_false,cipher,EtM.decodeArgs_pair]
  by_cases h : cipher r ∈ rs.map cipher ∨ r.d.length ∉ p.adLens
  · change ((if cipher r ∈ rs.map cipher ∨ r.d.length ∉ p.adLens then _ else _ : PMF (W × List W)).map _) true ≤ _
    rw [if_pos h]
    simp [PMF.pure_map,AuthenticatedRejection.validReply]
  · have hr := (fresh rs r).mp (fun e => h (Or.inl e))
    change ((if cipher r ∈ rs.map cipher ∨ r.d.length ∉ p.adLens then _ else _ : PMF (W × List W)).map _) true ≤ _
    rw [if_neg h,PMF.map_comp]
    unfold MAC.forgeryWins word
    simp only [EtM.decodeArgs_pair,hm,hr,not_false_eq_true,and_self,ite_true]
    exact decrypt_le p E M k r

end Foundations.OneAssociatedForgery
