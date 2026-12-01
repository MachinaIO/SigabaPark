import Definitions.Def_Foundations_IDMarkedFamily
import Definitions.Def_Foundations_IDMarkedCoupling
/-! # The original four-channel adversary running with one marked verifier
The live machine restores the adversary after every request. Its external
state and output have the same joint law as the public marked-slot game. -/
namespace Foundations.IDMarkedClient
open SigabaNeo Cslib IDHostCircuit IDNormalizedPorts IDCheckedRegisters IDMarkedFamily IDMarkedResume
noncomputable def machine (i : Setting) (A : Machine 4) (vk : W) :=
  IDWholeRelay.wrapper (IDMarkedFamily.ports i) A (store vk (IDSessionResume.initial i.k.r i.k.h [])) (IDNormalizedWrapper.L i.k+i.lim)
noncomputable def clipped {τ : Type} (lim : ℕ) (O : Fin 4 × W → StateT τ PMF W) (q : Fin 4 × W) (s : τ) :=
  (O q s).map (fun a => (a.1.take lim,a.2))
private theorem postAux {τ : Type} (i : Setting) (M : Machine) (ch : Fin 4) (q vk : W)
    (s : IDSessionResume.State i.k.r i.k.h) (t : τ) (g : W → W → W → Prop) (O : Fin 4 × W → StateT τ PMF W)
    (exec : ∀ w : W,w.length≤ i.lim → M.run (IDContinuationRun.packed q (store vk s) w)=
      (Probability.PMF.uniformOfFintype (IDNamedFork.C i.k.h)).map (fun c =>
        let a := after i.j g ch q s w c;encodeTuple [a.1,store vk a.2])) :
    IDSessionHandler.serve M ch i.lim q (store vk s) (request i.j ch q s) O t=
      (host i.j g (clipped i.lim O) (ch,q) (s,t)).map fun a => ((a.1,store vk a.2.1),a.2.2) := by
  have output (w : W) (hw : w.length≤ i.lim) :
      (M.run (IDContinuationRun.packed q (store vk s) w)).map
        (fun w => (IDReturnFrames.response w,IDReturnFrames.saved w)) =
      (Probability.PMF.uniformOfFintype (IDNamedFork.C i.k.h)).map (fun c =>
        let a := after i.j g ch q s w c;(a.1,store vk a.2)) := by
    rw [exec w hw,PMF.map_comp]
    apply congrArg (fun f => PMF.map f _)
    funext c;exact Prod.ext (IDReturnFrames.pair ..).1 (IDReturnFrames.pair ..).2
  unfold IDSessionHandler.serve host
  dsimp only
  cases e : request i.j ch q s with
  | none =>
    rw [output [] (Nat.zero_le _)]
    simp only [after,e,Option.isSome_none,Bool.false_eq_true,ite_false,PMF.map_comp];rfl
  | some b =>
    change _=PMF.map (fun a => ((a.1,store vk a.2.1),a.2.2)) (PMF.map (fun a => (a.1,forwarded ch s,a.2))
      ((O (ch,b) t).map (fun a => (a.1.take i.lim,a.2))))
    conv_rhs => rw [PMF.map_comp,PMF.map_comp,←PMF.bind_pure_comp]
    apply Probability.PMF.bind_congr_on_support
    intro a ha
    rw [output (a.1.take _) (List.length_take_le ..)]
    simp only [after,e,Option.isSome_some,ite_true,PMF.map_const,PMF.pure_map,Function.comp_apply]
    rw [PMF.map_comp];exact PMF.map_const ..
theorem capped {τ : Type} (i : Setting) (A : Machine 4) (time : A.time≤ i.k.T) (vk : W)
    (key : vk.length≤ i.k.keySize) (keep : W → W) (g : W → W → W → Prop)
    (law : IDDirectBridge.Laws i.k.p i.k.I i.k.h vk keep g) (O : Fin 4 × W → StateT τ PMF W)
    (x : W) (t : τ) :
    (machine i A vk).runWith O x t=
      (A.runWith (IDRepeatedHost.publicHost (clipped i.lim O) i.j i.k.p i.k.I vk) x
        (IDMarkedCoupling.project keep i.j (IDSessionResume.initial i.k.r i.k.h [],t))).map (fun a => (a.1,a.2.2.2)) := by
  rw [IDMarkedCoupling.run keep i.j i.k.p i.k.I vk g law (clipped i.lim O),PMF.map_comp]
  apply IDWholeRelay.run (IDMarkedFamily.ports i) A _ O (store vk) (IDSessionSpace.Inv i.k.T i.k.U)
    (request i.j) (host i.j g (clipped i.lim O)) (fun s hs => stateFit i.k vk s key hs) _ _ _ _ (IDSessionSpace.fresh _ _ _ _ [] (Nat.zero_le _))
  · intro ch q s hq hs;exact IDMarkedFamily.decision i ch q vk s key hs (hq.trans time)
  · intro ch q s t hq hs
    exact postAux i (P i ch) ch q vk s t g O (fun w hw => installed i ch q vk w s key hs (hq.trans time) hw keep g law)
  · intro ch q s t hq hs v hv
    change v∈(host i.j g (clipped i.lim O) (ch,q) (s,t)).support at hv
    unfold host at hv
    split at hv
    · obtain ⟨c,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hv
      exact ⟨IDSessionSpace.next _ _ _ _ _ _ _ hs (hq.trans time),(IDRegisterWidth.reply _ _ _ _ _ _ _ hs).trans (Nat.le_add_right ..)⟩
    · obtain ⟨a,ha,rfl⟩ := (PMF.mem_support_map_iff ..).mp hv
      obtain ⟨b,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp ha
      exact ⟨preserve _ _ _ s hs,(List.length_take_le ..).trans (Nat.le_add_left ..)⟩
theorem run {τ : Type} (i : Setting) (A : Machine 4) (time : A.time≤ i.k.T) (vk : W)
    (key : vk.length≤ i.k.keySize) (keep : W → W) (g : W → W → W → Prop)
    (law : IDDirectBridge.Laws i.k.p i.k.I i.k.h vk keep g) (O : Fin 4 × W → StateT τ PMF W)
    (cap : ∀ a b v,v∈(O a b).support → v.1.length≤ i.lim) (x : W) (t : τ) :
    (machine i A vk).runWith O x t=
      (A.runWith (IDRepeatedHost.publicHost O i.j i.k.p i.k.I vk) x
        (IDMarkedCoupling.project keep i.j (IDSessionResume.initial i.k.r i.k.h [],t))).map (fun a => (a.1,a.2.2.2)) := by
  have eq : clipped i.lim O=O := by
    funext q t
    unfold clipped
    rw [←PMF.map_id (O q t)]
    conv_lhs => rw [PMF.map_id]
    apply Probability.PMF.map_congr_on_support
    intro a ha;rw [List.take_of_length_le (cap q t a ha)];rfl
  simpa only [eq] using capped i A time vk key keep g law O x t
end Foundations.IDMarkedClient
