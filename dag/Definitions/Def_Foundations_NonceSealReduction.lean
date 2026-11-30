import Definitions.Def_Foundations_NonceSealSubmission
import Definitions.Def_Foundations_NonceSealPrivacy
import Definitions.Def_Foundations_StreamCipher_Reduction

namespace Foundations.NonceSealReduction
open SigabaNeo AssociatedEtMForge NonceSealImpl AssociatedEtMHost

def project (rs : List Entry) := (rs.map Entry.nonce,rs.reverse.map signed)

/-- The simulator sees the encryption key and its own nonce log. Its sole external
operation is a signing query on the ciphertext and associated data. -/
noncomputable def router {σ : Type} (p : AEAD.Params) (E : NonceCipher.Params) (I : Impl NonceCipher.sig)
    (ke : W) (O : Fin 1 × W → StateT σ PMF W) (q : Fin 1 × W) (st : List W × σ) : PMF (W × List W × σ) :=
  match decodeArgs 3 q.2 with
  | some [m,d,N] =>
    if AEAD.IsMsg p m ∧ AEAD.IsAD p d ∧ N.length=p.nonceLen ∧ N ∉ st.1 then
      (NonceCipher.enc E I ke m N).bind fun c =>
        (O (0,encodeTuple [encodeTuple [c,d],N]) st.2).map fun z =>
          (encodeTuple [c,z.1],N::st.1,z.2)
    else PMF.pure ([],st)
  | _ => PMF.pure ([],st)

theorem step (s : ℕ) (E : NonceCipher.Params) (I : Impl NonceCipher.sig) (M : NonceMAC.Params)
    (J : Impl NonceMAC.sig) (ad : Finset ℕ) (ke km : W) (he : ke.length=E.keyLen)
    (hn : E.nonceLen=M.nonceLen) (dom : NonceSealCorrect.AuthDomain E I M ad) (q : Fin 1 × W) (rs : List Entry) :
    let p := params s E M ad
    router p E I ke (NonceMAC.signOracle M J km) q (project rs) =
      (localCI p E I M J ke km q rs).map (fun z => (z.1,project z.2)) := by
  dsimp only
  unfold router localCI
  simp only [project]
  split
  next m d N h =>
    simp only [h]
    split
    next hg =>
      simp only [hg,ite_true]
      obtain ⟨hm,hd,hi,hf⟩ := hg
      rw [PMF.map_bind]
      apply Cslib.Probability.PMF.bind_congr_on_support
      intro c hc
      have hv := dom ke m d N he hm hd hi c hc
      have hn' : NonceMAC.IsNonce M N := hi.trans hn
      have hh : decodeArgs 2 (encodeTuple [encodeTuple [c,d],N]) = some [encodeTuple [c,d],N] :=
        CPACipher.decodeArgs_encodeTuple [encodeTuple [c,d],N]
      simp [NonceMAC.signOracle,hh,hv,hn',signed,List.map_map,Function.comp_def,hf,PMF.map_comp,List.map_reverse]
    next hg => simp only [hg,ite_false,PMF.pure_map]
  next h =>
    split
    next m d N e => exact (h m d N e).elim
    next => simp [PMF.pure_map]

noncomputable def routed (s : ℕ) (E : NonceCipher.Params) (I : Impl NonceCipher.sig) (M : NonceMAC.Params)
    (J : Impl NonceMAC.sig) (ad : Finset ℕ) (ke km : W) (A : Machine 1) :=
  let p := params s E M ad
  (A.runWith (router p E I ke (NonceMAC.signOracle M J km)) (AEAD.paramsWord p) ([],[])).bind fun z =>
    ((AssociatedEtMForge.machine A.time).run z.1).bind (NonceMAC.forgeryWins M J km z.2.2)

theorem fixed (s : ℕ) (E : NonceCipher.Params) (I : Impl NonceCipher.sig) (M : NonceMAC.Params)
    (J : Impl NonceMAC.sig) (ad : Finset ℕ) (ke km : W) (he : ke.length=E.keyLen) (hk : km.length=M.keyLen)
    (hn : E.nonceLen=M.nonceLen) (dom : NonceSealCorrect.AuthDomain E I M ad) (A : Machine 1) :
    let p := params s E M ad
    let Z := impl p E I M J
    ((A.runWith (AEAD.ciOracle p Z (ke++km)) (AEAD.paramsWord p) []).bind
      (fun z => AEAD.ciWin p Z (ke++km) z.2 z.1)) true ≤ routed s E I M J ad ke km A true := by
  let p := params s E M ad
  have h := Relay.runWith_stateMap _ _ project (step s E I M J ad ke km he hn dom) (A.machine.runOracle A.time (AEAD.paramsWord p)) []
  change A.runWith (router p E I ke (NonceMAC.signOracle M J km)) (AEAD.paramsWord p) ([],[]) =
    (A.runWith (localCI p E I M J ke km) (AEAD.paramsWord p) []).map _ at h
  dsimp only
  rw [← NonceSealIntegrity.history s E I M J ad ke km he hk A,routed,h,PMF.bind_map,PMF.bind_map]
  apply EtM.bind_apply_le
  intro z hz
  have hlen := StreamCipher.length_output_le A (localCI p E I M J ke km) (AEAD.paramsWord p) [] z hz
  have le := NonceSealSubmission.total_score s E I M J ad ke km he hn z.2 z.1 A.time hlen
  simp only [EtM.prob_true] at le
  exact (ENNReal.toReal_le_toReal (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp le

theorem averaged (s : ℕ) (E : NonceCipher.Params) (I : Impl NonceCipher.sig) (M : NonceMAC.Params)
    (J : Impl NonceMAC.sig) (ad : Finset ℕ) (hn : E.nonceLen=M.nonceLen)
    (dom : NonceSealCorrect.AuthDomain E I M ad) (A : Machine 1) :
    let p := params s E M ad
    prob (AEAD.ciExp p (impl p E I M J) A) (·=true) ≤
      prob ((uniformWord M.keyLen).bind (fun km => (uniformWord E.keyLen).bind
        (fun ke => routed s E I M J ad ke km A))) (·=true) := by
  dsimp only
  rw [EtM.prob_true,EtM.prob_true,AEAD.ciExp]
  apply ENNReal.toReal_mono (PMF.apply_ne_top _ _)
  rw [show uniformWord (params s E M ad).keyLen = _ from Cslib.BitString.uniformList_add E.keyLen M.keyLen,
    PMF.bind_bind]
  conv_rhs => rw [PMF.bind_comm]
  apply EtM.bind_apply_le
  intro ke he
  rw [PMF.bind_map]
  apply EtM.bind_apply_le
  intro km hk
  exact fixed s E I M J ad ke km (Cslib.BitString.length_of_mem_support_uniformList he)
    (Cslib.BitString.length_of_mem_support_uniformList hk) hn dom A

end Foundations.NonceSealReduction
