import Definitions.Def_Foundations_IDRawTyped
import Definitions.Def_Foundations_IDInitialRegisters
/-! # A marked-slot adversary independent of the generated verification key
A single runtime machine reads the ordinary challenger's public game input.
The selected slot and adversary output have their original joint distribution
after honest key generation. -/
namespace Foundations.IDGeneratedMarked
open SigabaNeo Cslib IDHostCircuit IDNormalizedPorts IDCheckedRegisters IDMarkedFamily IDMarkedResume
open IDMarkedClient (clipped)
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
private theorem capped {τ : Type} (i : Setting) (A : Machine 4) (time : A.time≤ i.k.T) (vk : W)
    (key : vk.length≤ i.k.keySize) (keep : W → W) (g : W → W → W → Prop)
    (law : IDDirectBridge.Laws i.k.p i.k.I i.k.h vk keep g) (O : Fin 4 × W → StateT τ PMF W)
    (x : W) (t : τ) :
    IDRawTyped.view (IDMarkedFamily.ports i) A (store vk (IDSessionResume.initial i.k.r i.k.h [])) O x t=
      (A.runWith (IDRepeatedHost.publicHost (clipped i.lim O) i.j i.k.p i.k.I vk) x
        (IDMarkedCoupling.project keep i.j (IDSessionResume.initial i.k.r i.k.h [],t))).map (fun a => (a.1,a.2.2.2)) := by
  rw [IDMarkedCoupling.run keep i.j i.k.p i.k.I vk g law (clipped i.lim O),PMF.map_comp]
  apply IDRawTyped.run (IDMarkedFamily.ports i) A (IDNormalizedWrapper.L i.k+i.lim) O (store vk) (IDSessionSpace.Inv i.k.T i.k.U)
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

def cap (k : Config) := 2*(ID.paramsWord k.p).length+2*k.keySize+2
noncomputable def machine (i : Setting) (A : Machine 4) :=
  IDRuntimeWrapper.machine (IDRawTyped.code (IDMarkedFamily.ports i))
    (IDInitialRegisters.machine (GlueP.wordMP []) (cap i.k) 0 i.k.r) (cap i.k) 0 A
theorem fixed (i : Setting) (A : Machine 4) (time : A.time≤ i.k.T) (vk : W)
    (key : vk.length≤ i.k.keySize) (keep : W → W) (g : W → W → W → Prop)
    (law : IDDirectBridge.Laws i.k.p i.k.I i.k.h vk keep g) {τ : Type}
    (O : Fin 4 × W → StateT τ PMF W) (t : τ) :
    (machine i A).runWith O (IDRelayGame.input i.k.p vk) t=
      (IDMarkedClient.machine i A vk).runWith O (IDRelayGame.input i.k.p vk) t := by
  have bound : (IDRelayGame.input i.k.p vk).length≤cap i.k := by simp only [IDRelayGame.input,GGMRoutine.len_pair,cap];omega
  rw [machine,IDRuntimeWrapper.run _ _ _ _ _ _ _ bound,IDInitialRegisters.empty _ _ _ _ i.k.h _ bound,PMF.pure_bind]
  exact (capped i A time vk key keep g law O _ t).trans (IDMarkedClient.capped i A time vk key keep g law O _ t).symm
theorem game (p : ID.Params) (I : Impl ID.sig) (r h : ℕ) (A : Machine 4) (j : Fin r)
    (keep : W → W → W) (g : W → W → W → W → Prop)
    (laws : ∀ k∈(ID.gen p I).support,IDDirectBridge.Laws p I h k.1 (keep k.1) (g k.1)) :
    let cfg := IDGeneratedSessions.config p I r h A
    (ID.exp p I ID.Attack.eavesdropping (machine ⟨cfg,j,IDHonestReply.limit I⟩ A))=
      (IDRepeatedHost.real r p I A).map (fun a => (a.1,a.2.2 j)) := by
  intro cfg
  rw [←IDGeneratedSessions.marked p I r h A j keep g laws]
  unfold ID.exp
  apply Probability.PMF.bind_congr_on_support
  intro k hk
  let i : Setting := ⟨cfg,j,IDHonestReply.limit I⟩
  have O : (fun q : Fin 4 × W => ID.oracle p I ID.Attack.eavesdropping k.1 k.2
      (ID.Attack.eavesdropping.channels.get q.1,q.2))=IDRepeatedHost.ordinary p I k.1 k.2 := by
    funext q;rcases q with ⟨o,w⟩;fin_cases o <;> rfl
  exact (congrArg (fun host : Fin 4 × W → StateT ID.GameState PMF W =>
    (machine i A).runWith host (IDRelayGame.input p k.1) {}) O).trans
    (fixed i A (Nat.le_refl _) k.1 (IDGeneratedSessions.fits _ _ _ hk) (keep _) (g _) (laws k hk) (IDRepeatedHost.ordinary p I k.1 k.2) ({} : ID.GameState))
end Foundations.IDGeneratedMarked
