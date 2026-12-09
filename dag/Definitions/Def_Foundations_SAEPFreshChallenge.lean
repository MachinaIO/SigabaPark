import Definitions.Def_Foundations_OAEPFreshChallenge
/-! # RSA-SAEP+ random challenge
The checksum at the first tag cannot populate the mask coordinate. Even
with the seed fixed, the masked high part is exactly uniform. Sampling
the seed makes the entire short RSA representative uniform. -/
namespace Foundations.SAEPFreshChallenge
open SigabaNeo Cslib ROM OAEPPlusROM
theorem high (w : Widths) (m r : Word) (hm : m.length=w.msg) (hr : r.length=w.seed) :
    (saepPad w m r empty).map Prod.fst =
      (uniformWord (w.msg+w.tag)).map (·++r) := by
  let p := params w
  let T := call w false true w.tag (m++r) empty
  have cap : (OAEPMaskingROM.code false (true::(m++r))).length≤p.maxInput := by
    simp [OAEPMaskingROM.code,p,params,hm,hr];omega
  have cap' : (OAEPMaskingROM.code false (false::r)).length≤p.maxInput := by
    simp [OAEPMaskingROM.code,p,params,hr];omega
  change ((T.bind fun a => (call w false false (w.msg+w.tag) r a.2).bind fun b =>
    PMF.pure (OTP.xorWord (m++a.1) b.1++r,b.2)).map Prod.fst)=_
  rw [PMF.map_bind,← PMF.bind_const T ((uniformWord (w.msg+w.tag)).map (·++r))]
  apply Probability.PMF.bind_congr_on_support
  intro a ha
  change a∈(OAEPMaskingROM.call p false w.tag (true::(m++r)) empty).support at ha
  rw [OAEPMaskingROM.call,hash_fresh _ _ _ _ cap rfl,PMF.map_comp] at ha
  obtain ⟨tag,ht,rfl⟩ := (PMF.mem_support_map_iff ..).mp ha
  have taglen := BitString.length_of_mem_support_uniformList ht
  let st := program (record false empty (false::true::(m++r))) (false::true::(m++r)) tag
  have miss : st.table.lookup (OAEPMaskingROM.code false (false::r))=none := by
    simp [st,empty,program,record,List.lookup,OAEPMaskingROM.code]
  have len : (m++tag.take w.tag).length=w.msg+w.tag := by
    simp [hm,taglen,p,params]
  have eq := OAEPFreshChallenge.trunc_shift p false (w.msg+w.tag) (false::r) (m++tag.take w.tag)
    st cap' miss (by simp [p,params] <;> omega) len
  rw [←eq,PMF.map_comp]
  simp only [PMF.map,PMF.bind_bind,Function.comp_def,PMF.pure_bind]
  rfl

theorem representative (w : Widths) (m : Word) (hm : m.length=w.msg) :
    ((uniformWord w.seed).bind fun r => (saepPad w m r empty).map Prod.fst) =
      uniformWord (w.msg+w.tag+w.seed) := by
  change _ = BitString.uniformList ((w.msg+w.tag)+w.seed)
  rw [BitString.uniformList_add]
  calc _ = (uniformWord w.seed).bind (fun r => (uniformWord (w.msg+w.tag)).map (·++r)) := by
             apply Probability.PMF.bind_congr_on_support
             intro r hr;exact high w m r hm (BitString.length_of_mem_support_uniformList hr)
       _ = _ := PMF.bind_comm _ _ (fun r v => PMF.pure (v++r))

theorem ciphertext (w : Widths) (N e : ℕ) (m : Word) (hm : m.length=w.msg) :
    (SAEPPlusRSA.enc w N e m empty).map Prod.fst =
      (uniformWord (SAEPPlusRSA.width w)).map
        (fun x => SAEPPlusRSA.digits N.size ((SAEPPlusRSA.number x)^e%N)) := by
  rw [show SAEPPlusRSA.width w=w.msg+w.tag+w.seed from rfl,←representative w m hm]
  unfold SAEPPlusRSA.enc
  simp [StateT.bind,StateT.lift,StateT.pure,bind,pure,PMF.map,PMF.bind_bind,Function.comp_def,PMF.pure_bind]

end Foundations.SAEPFreshChallenge
