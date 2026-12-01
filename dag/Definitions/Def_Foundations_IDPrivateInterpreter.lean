import Definitions.Def_Foundations_IDPrivateHostInv
import Definitions.Def_Foundations_IDPrivateBoot
/-! # One-step coupling to the honest four-channel challenger
Honest external replies fit the native reply clock. Projecting the local typed
bank after a request gives the physical machine's returned word and saved tapes. -/
namespace Foundations.IDPrivateInterpreter
open SigabaNeo Cslib IDHostCircuit IDPrivateAnswers IDPrivateDelivery IDPrivateCapacity
open IDRepeatedHost (State Store publicHost ordinary)
def project {r : ℕ} (vk : W) (v : Bool × Store r × ID.GameState) := (saved vk (localState v),v.2.2)
private theorem unpack {r : ℕ} (vk : W) (D : PMF (W × State r)) (P : Machine) (x : W) (h : P.run x=D.map (emit vk)) :
    (P.run x).map (fun w => (IDReturnFrames.response w,IDReturnFrames.saved w)) =
      D.map (fun a => (a.1,saved vk a.2)) := by
  rw [h,PMF.map_comp]
  apply congrArg (fun f => PMF.map f D)
  funext a
  exact Prod.ext (IDReturnFrames.pair ..).1 (IDReturnFrames.pair ..).2
private theorem serve {r : ℕ} (j : Fin r) (p : ID.Params) (I : Impl ID.sig) (vk sk : W) (ch : Fin 4)
    (q : W) (s : State r) (t : ID.GameState) (ht : IDHonestReply.Inv t) (req : Option W) (P : Machine)
    (exec : ∀ w,w.length≤IDHonestReply.limit I → P.run (IDContinuationRun.packed q (saved vk s) w)=
      (answer j p I vk ch q w s).map (emit vk)) :
    (IDSessionHandler.serve P ch (IDHonestReply.limit I) q (saved vk s) req (ordinary p I vk sk) t).map
      (fun a => (a.1.1,a.1.2,a.2))=
    (deliver j p I vk ch q s t (ordinary p I vk sk) req).map (fun a => (a.1,project vk a.2)) := by
  cases req with
  | none =>
    simp only [IDSessionHandler.serve,deliver,unpack _ _ _ _ (exec [] (Nat.zero_le _)),PMF.map_comp];rfl
  | some b =>
    simp only [IDSessionHandler.serve,deliver,PMF.map_bind]
    apply Probability.PMF.bind_congr_on_support
    intro a ha
    have lim := (IDHonestReply.step p I vk sk (ch,b) t ht a ha).2
    rw [List.take_of_length_le lim,unpack _ _ _ _ (exec a.1 lim)]
    simp only [PMF.map_comp];rfl
attribute [local irreducible] IDPrivatePort.post IDPrivateRouter.decision
theorem step {r : ℕ} (p : ID.Params) (I : Impl ID.sig) (A : Machine 4) (j : Fin r) (vk sk : W)
    (key : vk.length≤(I.machine ID.Alg.gen).time) (ch : Fin 4) (q : W) (hq : q.length≤A.time)
    (v : Bool × Store r × ID.GameState) (h : IDPrivateHostInv.Valid I j v) :
    IDRawWrapper.joint (IDPrivateBoot.code (job p I A j) I (IDHonestReply.limit I)) (ordinary p I vk sk)
      (ch,q) (project vk v)=
    (publicHost (ordinary p I vk sk) j p I vk (ch,q) v).map (fun a => (a.1,project vk a.2)) := by
  let i := job p I A j
  let s := localState v
  have bs := fun k => (h.1.2.1 k).2
  have fit (w : W) (b : w.length≤IDHonestReply.limit I) := fits p I A j vk q w s.1 s.2 key bs hq b
  change _=(publicHost (ordinary p I vk sk) i.mark p I vk (ch,q) (combine s v.2.2)).map _
  rw [←equals i p I vk q ch s v.2.2 (ordinary p I vk sk)]
  change (((IDPrivateRouter.decision ch).gate i).M.run (encodeTuple [q,saved vk s])).bind _=_
  have dec : ((IDPrivateRouter.decision ch).gate i).M.run (encodeTuple [q,saved vk s])=
      PMF.pure (IDRequestRoute.optionWord (IDPrivateRouter.request i ch s.1 q)) :=
    IDPrivateRouter.run i ch vk q s.1 (IDPrivateProjection.encode s.2) (fit [] (Nat.zero_le _)).2.1
  rw [dec,
    PMF.pure_bind,IDRawDecision.roundtrip]
  apply serve j p I vk sk ch q s v.2.2 h.2
  intro w hw
  exact realized j p I A vk q w ch s h.1 (fit w hw).2.2
end Foundations.IDPrivateInterpreter
