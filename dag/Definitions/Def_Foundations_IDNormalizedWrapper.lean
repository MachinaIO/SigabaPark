import Definitions.Def_Foundations_IDNormalizedPorts
import Definitions.Def_Foundations_IDSessionKernel
/-! # The original four-channel adversary running against one external challenge port
The hidden bank, transcript tail and chronology persist across every request.
The whole execution preserves the external host state and the adversary's
native output, including exhaustion of the original machine clock. -/
namespace Foundations.IDNormalizedWrapper
open SigabaNeo Cslib IDHostCircuit IDNormalizedPorts IDCheckedRegisters IDSessionKernel
open IDNamedFork (C)
def L (k : Config) := k.U+2*k.h+4
noncomputable def machine (k : Config) (A : Machine 4) (vk : W) (ts : List W) :=
  IDWholeRelay.wrapper (ports k) A (store vk (IDSessionResume.initial k.r k.h ts)) (L k)
theorem bounded {τ : Type} (k : Config) (o : O τ k.h) (g : W → W → W → Prop) (ch : Fin 4) (q : W)
    (s : IDSessionResume.State k.r k.h) (t : τ) (hq : q.length≤k.T) (inv : IDSessionSpace.Inv k.T k.U s)
    (a : W × IDSessionResume.State k.r k.h × τ) (ha : a∈(joint o g (ch,q) (s,t)).support) :
    IDSessionSpace.Inv k.T k.U a.2.1 ∧ a.1.length≤L k := by
  unfold joint at ha
  split at ha
  · rw [PMF.mem_support_pure_iff] at ha;subst a
    exact ⟨IDSessionSpace.next _ _ _ _ _ _ _ inv hq,IDRegisterWidth.reply _ _ _ _ _ _ _ inv⟩
  · rw [PMF.mem_support_map_iff] at ha
    obtain ⟨v,_,rfl⟩ := ha
    exact ⟨IDSessionSpace.next _ _ _ _ _ _ _ inv hq,IDRegisterWidth.reply _ _ _ _ _ _ _ inv⟩
private theorem postAux {τ : Type} (k : Config) (P : Machine) (o : O τ k.h) (vk : W) (g : W → W → W → Prop)
    (ch : Fin 4) (q : W) (s : IDSessionResume.State k.r k.h) (t : τ)
    (exec : ∀ r : Option (C k.h), P.run (IDContinuationRun.packed q (store vk s) (inWord r))=
      PMF.pure (let a := IDSessionResume.next g ch q s (challenge r);encodeTuple [a.1,store vk a.2])) :
    IDSessionHandler.serve P 0 k.h q (store vk s) (IDChallengePort.request ch q s.1.1.1 s.1.1.2) (encoded o) t=
      (joint o g (ch,q) (s,t)).map (fun a => ((a.1,store vk a.2.1),a.2.2)) := by
  have out (r : Option (C k.h)) :
      (P.run (IDContinuationRun.packed q (store vk s) (inWord r))).map
        (fun w => (IDReturnFrames.response w,IDReturnFrames.saved w)) =
      PMF.pure (let a := IDSessionResume.next g ch q s (challenge r);(a.1,store vk a.2)) := by
    rw [show P.run (IDContinuationRun.packed q (store vk s) (inWord r))=_ from exec r,PMF.pure_map]
    apply congrArg PMF.pure
    exact Prod.ext (IDReturnFrames.pair ..).1 (IDReturnFrames.pair ..).2
  unfold IDSessionHandler.serve joint
  dsimp only
  cases e : IDChallengePort.request ch q s.1.1.1 s.1.1.2 with
  | none => rw [show (P.run (IDContinuationRun.packed q (store vk s) [])).map _ = _ from out none,PMF.pure_map,PMF.pure_map];rfl
  | some w =>
    simp only [encoded,PMF.bind_map,PMF.map_comp,Function.comp_apply]
    rw [←PMF.bind_pure_comp]
    apply congrArg (PMF.bind (o w t))
    funext a
    simp only [Function.comp_apply]
    rw [←PMF.map_comp,List.take_of_length_le (by simp),show (P.run (IDContinuationRun.packed q (store vk s) (List.ofFn a.1))).map _=_ from out (some a.1),PMF.pure_map]
    rfl
theorem postLaw {τ : Type} (k : Config) (o : O τ k.h) (vk : W) (keep : W → W) (g : W → W → W → Prop)
    (law : IDDirectBridge.Laws k.p k.I k.h vk keep g) (key : vk.length≤k.keySize) (ch : Fin 4) (q : W)
    (s : IDSessionResume.State k.r k.h) (t : τ) (hq : q.length≤k.T) (inv : IDSessionSpace.Inv k.T k.U s) :
    IDSessionHandler.serve (post k ch) 0 k.h q (store vk s) (IDChallengePort.request ch q s.1.1.1 s.1.1.2) (encoded o) t=
      (joint o g (ch,q) (s,t)).map (fun a => ((a.1,store vk a.2.1),a.2.2)) :=
  postAux k (post k ch) o vk g ch q s t (fun r => IDNormalizedPorts.install k q vk s ch r keep g law key inv hq)
theorem run {τ : Type} (k : Config) (A : Machine 4) (time : A.time≤k.T) (vk : W) (ts : List W)
    (key : vk.length≤k.keySize) (supply : (encodeTuple ts).length≤k.U) (keep : W → W) (g : W → W → W → Prop)
    (law : IDDirectBridge.Laws k.p k.I k.h vk keep g) (o : O τ k.h) (x : W) (t : τ) :
    (machine k A vk ts).runWith (encoded o) x t =
      (A.runWith (joint o g) x (IDSessionResume.initial k.r k.h ts,t)).map (fun a => (a.1,a.2.2)) := by
  apply IDWholeRelay.run (ports k) A (L k) (encoded o) (store vk) (IDSessionSpace.Inv k.T k.U)
    (fun ch q s => IDChallengePort.request ch q s.1.1.1 s.1.1.2) (joint o g)
    (fun s inv => stateFit k vk s key inv) _ _ _ _ (IDSessionSpace.fresh _ _ _ _ _ supply)
  · intro ch q s hq inv;exact decision k q vk s ch key inv (hq.trans time)
  · intro ch q s t hq inv;exact postLaw k o vk keep g law key ch q s t (hq.trans time) inv
  · intro ch q s t hq inv;exact bounded k o g ch q s t (hq.trans time) inv
end Foundations.IDNormalizedWrapper
