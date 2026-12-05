import Definitions.Def_Foundations_IDGeneratedBudget

/-! # Embedding the direct identification channels in a single repeated slot
Begin passes unchanged. Every open and finish is addressed to slot zero, and
the original verifier reply is delivered to the resumed three-channel machine.
The transcript channel is unreachable. -/
namespace Foundations.IDDirectSlotPort
open SigabaNeo Cslib IDHostCircuit IDNativeOutput
def payload (ch : Fin 3) (q : W) := if ch=0 then q else encodeTuple [[],q]
noncomputable def decision (ch : Fin 3) : Wire raw :=
  let q := (root raw).atField 0
  tupleW [if ch=0 then q else (literal raw []).pair q]
noncomputable def answer : Wire raw := ((root raw).atField 1).pair (literal raw [])
def cap (T L : ℕ) := 4*T+2*L+8
theorem decide_run (ch : Fin 3) (T L : ℕ) (q : W) (fit : q.length≤T) :
    ((decision ch).gate (cap T L)).M.run (encodeTuple [q,[]])=
      PMF.pure (IDRequestRoute.optionWord (some (payload ch q))) := by
  let d : raw.D (cap T L) := ⟨encodeTuple [q,[]],by simp [GGMRoutine.len_pair,cap];omega⟩
  apply ((decision ch).run _ d).trans
  apply congrArg PMF.pure
  rw [decision,tuple_value]
  by_cases e : ch=0 <;> simp [e,payload,IDRequestRoute.optionWord,value_at,Wire.pair,d,root,raw,nth_tuple,List.getD,literal]
theorem answer_run (T L : ℕ) (q w : W) (fit : q.length≤T) (short : w.length≤L) :
    (answer.gate (cap T L)).M.run (IDContinuationRun.packed q [] w)=PMF.pure (encodeTuple [w,[]]) := by
  let d : raw.D (cap T L) := ⟨_,by change (IDContinuationRun.packed q [] w).length≤_;simp [IDContinuationRun.packed,GGMRoutine.len_pair,cap];omega⟩
  exact (answer.run _ d).trans (congrArg PMF.pure (by simp [answer,Wire.pair,value_at,d,root,raw,IDContinuationRun.packed,nth_tuple,List.getD,literal]))
noncomputable def ports (T L : ℕ) : IDWholeRelay.Ports 3 4 :=
  let D := fun ch => ((decision ch).gate (cap T L)).M
  let P := fun _ : Fin 3 => (answer.gate (cap T L)).M
  let base := GlueP.wordMP []
  ⟨IDCarrier.scan base (IDCarrier.all D P),D,P,IDCarrier.preFit base D P,IDCarrier.postFit base D P,
    Fin.succ,L,0⟩
noncomputable def machine (A : Machine 3) (L : ℕ) := IDWholeRelay.wrapper (ports A.time L) A [] L
noncomputable def oracle {τ : Type} (O : Fin 4 × W → StateT τ PMF W) (L : ℕ) (q : Fin 3 × W) (t : τ) :=
  (O (q.1.succ,payload q.1 q.2) t).map (fun a => (a.1.take L,a.2))
theorem run {τ : Type} (A : Machine 3) (L : ℕ) (O : Fin 4 × W → StateT τ PMF W) (x : W) (t : τ) :
    (machine A L).runWith O x t=A.runWith (oracle O L) x t := by
  let joint := fun q : Fin 3 × W => fun s : Unit × τ => (oracle O L q s.2).map (fun a => (a.1,(),a.2))
  have h := IDWholeRelay.run (ports A.time L) A L O (fun _ : Unit => ([]:W)) (fun _ => True)
    (fun o q _ => some (payload o q)) joint (by simp [ports])
    (fun o q _ fit _ => decide_run o _ _ q fit)
  have done := h (by
    intro o q u t fit _
    simp only [ports,IDSessionHandler.serve,joint,oracle,PMF.map_comp]
    conv_rhs => rw [←PMF.bind_pure_comp]
    apply Probability.PMF.bind_congr_on_support
    intro a _
    simp only [answer_run A.time L q _ fit (List.length_take_le ..),PMF.pure_map,(IDReturnFrames.pair _ []).1,(IDReturnFrames.pair _ []).2]
    simp only [Function.comp_apply,(IDReturnFrames.pair _ []).1,(IDReturnFrames.pair _ []).2]) (by
      intro o q s t fit _ a ha
      obtain ⟨b,hb,rfl⟩ := (PMF.mem_support_map_iff ..).mp ha
      obtain ⟨c,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hb
      exact ⟨trivial,List.length_take_le ..⟩) () trivial x t
  have same := SchnorrID.runWith_stateMap_inv joint (oracle O L) Prod.snd (fun _ => True)
    (by intro q s _;simp only [joint,PMF.map_comp];exact (PMF.map_id _).symm)
    (by simp) (A.machine.runOracle A.time x) ((),t) trivial
  exact done.trans same.symm
end Foundations.IDDirectSlotPort
