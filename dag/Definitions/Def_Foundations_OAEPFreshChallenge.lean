import Definitions.Def_Foundations_OAEPTranscriptInverse
import Definitions.Def_Foundations_Impl_StreamCipher
/-! # Marginal law of the honest OAEP challenge
Starting with the empty shared oracle, masking a fixed seed and formatted
message gives two independent uniform blocks. The internal table still
contains the bindings, which matter in subsequent adaptive interactions. -/
namespace Foundations.OAEPFreshChallenge
open SigabaNeo Cslib ROM OAEPMaskingROM

theorem shift (n : ℕ) (m : Word) (hm : m.length=n) :
    (uniformWord n).map (OTP.xorWord m)=uniformWord n := by
  subst n
  exact StreamCipher.uniformWord_bind_xorWord _ _ le_rfl

theorem trunc_shift (p : ROM.Params) (b : Bool) (n : ℕ) (x m : Word) (s : ROM.State)
    (cap : (code b x).length≤p.maxInput) (miss : s.table.lookup (code b x)=none)
    (hlen : n≤p.outLen) (hm : m.length=n) :
    (call p b n x s).map (fun a => OTP.xorWord m a.1)=uniformWord n := by
  rw [←shift n m hm,←fresh p b x n s cap miss hlen,PMF.map_comp];rfl

theorem independent (h z : ℕ) (r d : Word) (hr : r.length=h) (hd : d.length=z) :
    (pad h z r d empty).map Prod.fst =
      (uniformWord z).bind fun v => (uniformWord h).map (·,v) := by
  let p := params h z
  have br : (code false r).length≤p.maxInput := by simp [p,params,code,hr]
  have bz : z≤p.outLen := le_max_right .. 
  have bh : h≤p.outLen := le_max_left ..
  let u := call p false z r empty
  have first : u.map (fun a => OTP.xorWord d a.1)=uniformWord z :=
    trunc_shift _ _ _ _ _ _ br rfl bz hd
  change (((u.bind fun a => (call p true h (OTP.xorWord d a.1) a.2).bind
    fun b => PMF.pure ((OTP.xorWord r b.1,OTP.xorWord d a.1),b.2))).map Prod.fst)=_
  rw [←first,PMF.bind_map,PMF.map_bind]
  apply Probability.PMF.bind_congr_on_support
  intro a ha
  let v := OTP.xorWord d a.1
  have bv : (code true v).length≤p.maxInput := by simp [p,params,code,v,hd]
  have miss : a.2.table.lookup (code true v)=none := by
    change a∈(call p false z r empty).support at ha
    rw [call,hash_fresh _ _ _ _ br rfl,PMF.map_comp] at ha
    obtain ⟨raw,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp ha
    simp [code,program,record,empty,List.lookup,Function.comp_def]
  have key := trunc_shift p true h v r a.2 bv miss bh hr
  rw [←key]
  simp only [Function.comp_apply,PMF.map_comp]
  simp only [PMF.map,Function.comp_def,PMF.bind_bind,PMF.pure_bind]
  rfl

theorem ciphertext (f : OAEPGuardedGame.Format) (T : OAEPGuardedGame.Trapdoor) (pk m : Word)
    (valid : OAEPData.valid f.z f.digest m) :
    (OAEPGuardedGame.encrypt f T pk m empty).map Prod.fst =
      (uniformWord (f.h+f.z)).bind fun bits =>
        TDF.eval T.t T.impl pk (List.replicate 8 false ++ bits) := by
  let d := OAEPData.block f.z f.digest m
  have hd : d.length=f.z := OAEPData.size valid
  unfold OAEPGuardedGame.encrypt
  simp only [StateT.bind,StateT.lift,bind,pure,PMF.bind_bind,PMF.pure_bind]
  change (((uniformWord f.h).bind fun r => (pad f.h f.z r d empty).bind fun c =>
    (TDF.eval T.t T.impl pk (OAEPData.word f.h f.z c.1)).map (·,c.2)).map Prod.fst)=_
  rw [PMF.map_bind]
  calc _ = (uniformWord f.h).bind (fun _ => (uniformWord (f.h+f.z)).bind fun bits =>
               TDF.eval T.t T.impl pk (List.replicate 8 false ++ bits)) := by
             apply Probability.PMF.bind_congr_on_support
             intro r hr
             have key := independent f.h f.z r d (BitString.length_of_mem_support_uniformList hr) hd
             simp only [PMF.map_bind,PMF.map_comp]
             simp only [show ∀ (st : ROM.State), Prod.fst ∘ (fun (v : Word) => (v,st))=id from fun _ => rfl, PMF.map_id]
             let F := fun w => TDF.eval T.t T.impl pk (OAEPData.word f.h f.z w)
             have law := congrArg (fun g : PMF Pair => g.bind F) key
             simp only [PMF.bind_map,PMF.bind_bind,Function.comp_def] at law
             apply law.trans
             change _ = (BitString.uniformList (f.h+f.z)).bind _
             rw [BitString.uniformList_add,PMF.bind_bind]
             simp only [PMF.bind_map,Function.comp_def,OAEPData.word,List.append_assoc]
             exact PMF.bind_comm _ _ _
       _ = _ := PMF.bind_const ..
end Foundations.OAEPFreshChallenge
