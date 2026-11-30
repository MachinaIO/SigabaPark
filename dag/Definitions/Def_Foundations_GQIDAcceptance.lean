import Definitions.Def_Foundations_GQIDVerifier
import Definitions.Def_Foundations_GQThreeChannel
/-! # Acceptance on the arbitrary response supplied to the GQ direct game
The equivalence checks units, binary challenge range, and the verification
equation. Oversized or undersized responses reach a rejecting zero-key packet. -/
namespace Foundations.GQIDVerifier
open SigabaNeo SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib GQTape RSAHashBridge
open RSAHashStages SigmaShares LamportCanonU GQChecked
theorem checked (w h n e : ℕ) (vk t c z : W) (hw : h≤w) (hk : vk.length=w)
    (ht : t.length=w) (hc : c.length=h) (hz : z.length=w) :
    stated w n e (GQIDVerifier.packet vk t c z w h) ↔ Valid n e (val vk) (val t) (val c) (val z) := by
  let pad := SigmaProverFork.extend (w-h) c
  have lp : pad.length=w := by simp [pad,SigmaProverFork.extend,hc,Nat.add_sub_of_le hw]
  have vp : val pad=val c := RSATDF.InvModP.val_append_rep .. 
  let ws := [vk,t,pad,z]
  have dec := decodeTuple_encodeTuple ws
  change decodeTuple 4 (encodeTuple ws)=ws at dec
  have patternOK : FitsWord (pattern w) (encodeTuple ws) := by
    apply (match_fields ..).mpr
    refine ⟨ws,rfl,rfl,?_⟩
    intro a ha;apply (wild ..).mpr
    simp only [ws,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl <;> assumption
  unfold stated
  change (FitsWord _ (encodeTuple ws) ∧ Valid n e (val ((decodeTuple 4 (encodeTuple ws))[0]?.getD []))
    (val ((decodeTuple 4 (encodeTuple ws))[1]?.getD [])) (val ((decodeTuple 4 (encodeTuple ws))[2]?.getD []))
    (val ((decodeTuple 4 (encodeTuple ws))[3]?.getD []))) ↔ _
  simp [dec,patternOK,ws,vp]

theorem typed (w h n e : ℕ) [NeZero n] (hw : n<2^w) (y : U n) (t c z : W)
    (ht : t.length=w) (hc : c.length=h) (hz : z.length=w) :
    Valid n e (val (word w y)) (val t) (val c) (val z) ↔ GQThreeChannel.Good w h e id y t c z := by
  have ev (u : U n) : val (word w u)=(u:ZMod n).val :=
    ModArith.toBits_lt_val ((ZMod.val_lt _).trans hw)
  have wt (a : W) (ha : a.length=w) (r : UnitRep (val a) n) : a=word w (ZMod.unitOfCoprime (val a) r.2) := by
    unfold word encodeUnit
    rw [ZMod.coe_unitOfCoprime,ZMod.val_natCast_of_lt r.1,←ha,toBits_val]
  rw [ev]
  constructor
  · rintro ⟨_,tu,zu,ce,eq⟩
    refine ⟨_,_,⟨val c,ce⟩,wt t ht tu,RSATDF.InvModP.word_eq hc rfl,wt z hz zu,hc ▸ val_lt c,Units.ext ?_⟩
    simpa only [Units.val_pow_eq_pow_val,Units.val_mul,ZMod.coe_unitOfCoprime,ZMod.natCast_zmod_val] using eq
  · rintro ⟨t',z',d,rfl,rfl,rfl,hd,eq⟩
    rw [ev,ev,ModArith.toBits_lt_val hd]
    exact ⟨⟨ZMod.val_lt _,ZMod.val_coe_unit_coprime _⟩,⟨ZMod.val_lt _,ZMod.val_coe_unit_coprime _⟩,
      ⟨ZMod.val_lt _,ZMod.val_coe_unit_coprime _⟩,d.isLt,by simpa using congrArg (fun u : U n => (u:ZMod n)) eq⟩

open Classical in
theorem last_run (P w h n e : ℕ) [NeZero n] (hn : 1<n) (hw : n<2^w) (he : e<2^w) (hh : h≤w)
    (pw : W) (hp : pw.length=P) (y : U n) (u c z : W) (hc : c.length=h) :
    (last P w h n e).run (encodeTuple [pw,word w y,SchnorrID.vstOf (cut w u) c,z])=
      PMF.pure (encodeTuple [[decide (GQThreeChannel.Good w h e (cut w) y u c z)]]) := by
  have vlen : (SchnorrID.vstOf (cut w u) c).length=limbs2 w h := (SigmaORView.len_report (cut w u,c)).trans (by rw [cut_len,hc])
  rw [last,Machine.run_andThenLin,SigmaPacket.run_packet,PMF.pure_bind]
  by_cases hz : z.length=w
  · rw [dite_eq_left ((layout_match ..).mpr (by simp [ks,hp,word,vlen,hz])),Machine.run_andThenLin,
      route_law _ _ _ _ _ _ _ _ hp (by simp [word]) (cut_len ..) hc hz,PMF.pure_bind,run_validator w n e hn hw he]
    have iff := (checked w h n e (word w y) (cut w u) c z hh (by simp [word]) (cut_len ..) hc hz).trans
      (typed w h n e hw y _ c z (cut_len ..) hc hz)
    simp only [iff];rfl
  · have bad : ¬GQThreeChannel.Good w h e (cut w) y u c z := by
      rintro ⟨_,v,_,_,_,rfl,_,_⟩;exact hz (by simp [word])
    rw [dite_eq_right (fun ok => hz (by simpa [ks,hp,word,vlen] using (layout_match ..).mp ok)),Machine.run_andThenLin]
    unfold fallback
    rw [route_law _ _ _ _ _ _ _ _ (by simp) (by simp) (by simp) (by simp) (by simp),PMF.pure_bind,run_validator w n e hn hw he]
    have no := checked w h n e (toBits w 0) (toBits w 0) (toBits h 0) (toBits w 0) hh (by simp) (by simp) (by simp) (by simp)
    have zero : val (toBits w 0)=0 := ModArith.toBits_lt_val (by positivity)
    have wrong : ¬UnitRep 0 n := by simp [UnitRep];omega
    simp [no,bad,Valid,zero,wrong]
end Foundations.GQIDVerifier
