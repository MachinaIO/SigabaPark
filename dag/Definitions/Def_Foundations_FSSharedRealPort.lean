import Definitions.Def_Foundations_FSNativeAdmission
import Definitions.Def_Foundations_FSSharedHonest
import Definitions.Def_Foundations_FSHonestAdmission

/-! The checked real proof port. A Boolean recognizer sees the submitted
witness and statement. Rejected requests preserve the entire encoded state. -/
namespace Foundations.FSSharedRealPort
open SigabaNeo Cslib ROM SigmaProtocol FiatShamirROMProgramming FSSharedRoutes
open FSSharedDispatcher Cascade.PacketRoute Cascade.PacketChain ShamirRoot FSHonestAdmission
noncomputable def accept (pw : Word) (I : SigabaNeo.Impl SigmaProtocol.sig) (h : ROM.Params) (m n B : ℕ) :=
  chain (realArgs pw B) fun b => Cascade.PacketBranch.stage b (box (GGMHM.idM b))
    (FSSharedHonest.machine (I.machine Alg.commit) (I.machine Alg.respond) h m n b)
noncomputable def checked (pw : Word) (I : SigabaNeo.Impl SigmaProtocol.sig) (C : Machine)
    (h : ROM.Params) (m n B : ℕ) := chain (repeatReq B) fun b => chain (first b (box C)) (accept pw I h m n)
theorem law {R : Relation} (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig)
    (C : Machine) (h : ROM.Params) (m n B T : ℕ) (q : Word) (s : ROM.State)
    (ck : FSNativeAdmission.Decides R C T) (hq : q.length ≤ T) (ht : T ≤ n)
    (cm : (I.machine Alg.commit).time ≤ n) (rs : (I.machine Alg.respond).time ≤ n)
    (hp : (SigmaProtocol.paramsWord R p).length ≤ n) (hh : h.outLen ≤ n)
    (sz : ROMHashImpl.Sized h s) (rows : s.table.length ≤ m) (fit : (encodeTuple [state s,q]).length ≤ B) :
    (checked (SigmaProtocol.paramsWord R p) I C h m n B).M.run (encodeTuple [state s,q]) =
    (handler R p I h false (0,q) s).map view := by
  apply pure_chain _ _ _ _ (repeatReq_run _ _ _ fit)
  intro f
  apply pure_chain _ _ _ _ (ShamirRoot.carried _ (box C) q _ [q,state s] f (ck q hq))
  intro f
  apply pure_chain _ _ _ _ (realArgs_run _ _ _ _ _ f)
  intro f
  rw [Cascade.PacketBranch.run_stage _ _ _ _ _ _ f]
  cases eq : request R q with
  | none =>
    simp only [eq,Option.isSome_none,ite_false,ite_true]
    rw [show (box (GGMHM.idM _)).M.run _=_ from GGMHM.run_idM _ _ ((field_len _ _ (List.Mem.head _)).trans f)]
    simp [handler,eq,view]
  | some xy =>
    rcases xy with ⟨x,y⟩
    simp only [eq,Option.isSome_some,ite_true,List.cons_ne_nil,ite_false] at f ⊢
    have can := FSNativeAdmission.fields q x y eq
    have size := hq.trans ht
    rw [can] at size
    simp [GGM.length_encodeTuple'] at size
    have w : Turing.MultiTapeTM.frame (SigmaProtocol.paramsWord R p)++q=
        FSHonestProofPort.encoded (SigmaProtocol.paramsWord R p) (R.encX x) (R.encY y) := by rw [can];rfl
    rw [w] at f ⊢
    simp only [handler,eq,↓reduceIte]
    exact FSSharedHonest.law p I h m n _ x y s cm rs hp (by omega) (by omega) hh sz rows
      ((field_len _ _ (List.Mem.tail _ (List.Mem.head _))).trans f)
end Foundations.FSSharedRealPort
