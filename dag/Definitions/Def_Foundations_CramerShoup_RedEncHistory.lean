import Definitions.Def_Foundations_CramerShoup_RedLocalEncrypt
import Definitions.Def_Foundations_CramerShoup_RedCipherQuery

/-! # Replay history of the local encryption channel -/
namespace Foundations.CSM.EncHistory
open SigabaNeo SigabaNeo.Tape.Prog Cslib Turing PacketCode QueryState CramerShoup

def history (s : Data) : List Word := if s.replay = [] then [] else [s.replay]

theorem law (C : Comp) (hdom : C.pC.msgLens = C.p.msgLens) (s : Data) (b flag : Bool)
    (q : Word) (dq : Word → PMF Word) (bad : Word → Prop) :
    (LocalEncrypt.law C s b q).map (fun r => (r.1,history r.2,flag)) =
      hybO C b s.v s.w s.tag s.key dq bad (PKE.encOp,q) (history s,flag) := by
  have hn : QueryState.pre s ≠ [] := by
    simp [QueryState.pre,encodeTuple_cons,encodeTuple_nil,MultiTapeTM.frame]
  by_cases he : s.replay = []
  · cases hm : CPACipher.lorPair C.pC b q with
    | none =>
      simp [LocalEncrypt.law,hm,EncArgs.mark,ReturnEnc.update,history,he,
        hybO,encAns_lorPair C hdom,PMF.map_comp,Function.comp_def]
      exact PMF.map_const _ _
    | some m =>
      simp [LocalEncrypt.law,hm,EncArgs.mark,ReturnEnc.update,history,he,hn,
        hybO,encAns_lorPair C hdom,PMF.map_comp,Function.comp_def,QueryState.pre,
        encodeTuple_cons,encodeTuple_nil,List.append_assoc,MultiTapeTM.frame]
  · simp [LocalEncrypt.law,EncArgs.mark,ReturnEnc.update,history,he,hybO,
      PMF.map_comp,Function.comp_def]

    exact PMF.map_const _ _

end Foundations.CSM.EncHistory
