import Definitions.Def_Foundations_CramerShoup_RedForwardRoutine

/-! # Replay history after an external AE encryption query -/
namespace Foundations.CSM.ForwardHistory
open SigabaNeo SigabaNeo.Tape.Prog Cslib Turing PacketCode QueryState CramerShoup
variable (C : Comp)

theorem admission (b : Bool) (x : Word) :
    (CPACipher.lorPair C.pC false x).isSome = (CPACipher.lorPair C.pC b x).isSome := by
  have h := (AEGate.admission C.pC false x [true]).symm.trans (AEGate.admission C.pC b x [true])
  simpa using h

def wrapped (s : Data) (a : Word) := encodeTuple [s.v,s.w,s.tag,a]

theorem law (hdom : C.pC.msgLens = C.p.msgLens) (s : Data) (b flag : Bool) (k x : Word)
    (dq : Word → PMF Word) (bad : Word → Prop) (cs : List Word)
    (hh : EncHistory.history s = cs.map (wrapped s)) :
    (AE.ccaOracle C.pC C.e true b k (0,x) cs).map (fun r =>
      let z := ReturnEnc.update s (EncArgs.mark s (CPACipher.lorPair C.pC false x)) (r.1.take (Te C))
      (z.1,EncHistory.history z.2,flag)) =
    hybO C b s.v s.w s.tag k dq bad (PKE.encOp,x) (EncHistory.history s,flag) := by
  rw [hh]; unfold wrapped; rw [forward_encQuery C hdom b flag s.v s.w s.tag k x cs dq bad]
  rw [← PMF.bind_pure_comp,← PMF.bind_pure_comp]
  apply Cslib.Probability.PMF.bind_congr_on_support
  intro r hr
  have ha := admission C b x
  cases cs with
  | nil =>
    have he : s.replay = [] := by
      by_contra hn; simp [EncHistory.history,hn] at hh
    cases hm : CPACipher.lorPair C.pC b x with
    | none =>
      simp [AE.ccaOracle,hm] at hr
      subst r
      simp [EncArgs.mark,ReturnEnc.update,EncHistory.history,he,hm,ha,Function.comp_def]
    | some m =>
      simp [AE.ccaOracle,hm,PMF.mem_support_map_iff] at hr
      obtain ⟨c,hc,rfl⟩ := hr
      rw [← cipher_raw] at hc
      have hb := decoded_length _ _ _ hc
      change c.length ≤ Te C at hb
      simp [EncArgs.mark,ReturnEnc.update,EncHistory.history,he,hm,ha,Function.comp_def,
        QueryState.pre,encodeTuple_cons,encodeTuple_nil,List.append_assoc,MultiTapeTM.frame,List.take_of_length_le hb]
  | cons a l =>
    have he : s.replay ≠ [] := by intro he; simp [EncHistory.history,he] at hh
    simp [AE.ccaOracle] at hr
    subst r
    simp only [Function.comp_apply,EncArgs.mark,he,false_and,ite_false,ReturnEnc.update,ite_true,hh,
      List.map_cons,wrapped]

    rfl

end Foundations.CSM.ForwardHistory
