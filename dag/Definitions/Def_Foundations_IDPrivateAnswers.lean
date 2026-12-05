import Definitions.Def_Foundations_IDPrivatePortCases
import Definitions.Def_Foundations_IDPrivateHostSpace
/-! # Replies from four-channel marked requests after external delivery
The stored bank uses the actual verifier states. Transcript queries, phase
changes and marked slots resume with the external challenger's sampled reply. -/
namespace Foundations.IDPrivateAnswers
open SigabaNeo Cslib IDHostCircuit IDPrivateRouter IDPrivatePort IDPrivateProjection IDPrivateCapacity
open IDRepeatedHost (State readSlot single)
def saved {r : ℕ} (vk : W) (s : State r) := state vk s.1 (encode s.2)
def emit {r : ℕ} (vk : W) (a : W × State r) := encodeTuple [a.1,saved vk a.2]
noncomputable def answer {r : ℕ} (j : Fin r) (p : ID.Params) (I : Impl ID.sig) (vk : W) (ch : Fin 4)
    (q w : W) (s : State r) : PMF (W × State r) :=
  if ch=0 then PMF.pure (if s.1 then [] else w,s)
  else if ch=1 then PMF.pure (w,IDPrivateHostSpace.begin j s)
  else if s.1 then
    match readSlot q with
    | none => PMF.pure ([],s)
    | some (k,msg) =>
      if k=j then PMF.pure (w,s)
      else (single p I vk [] (if ch=2 then 4 else 5) msg (s.2 k)).map
        (fun a => (a.1,s.1,Function.update s.2 k a.2))
  else PMF.pure ([],s)
theorem realized {r : ℕ} (j : Fin r) (p : ID.Params) (I : Impl ID.sig) (A : Machine 4) (vk q w : W)
    (ch : Fin 4) (s : State r) (inv : IDPrivateHostSpace.Inv I j s)
    (fit : (packed vk q w s.1 (encode s.2)).length ≤ (job p I A j).N) :
    (post ch (job p I A j) (I.machine (IDPrivateCall.alg (decide (ch=2))))).M.run (packed vk q w s.1 (encode s.2)) =
      (answer j p I vk ch q w s).map (emit vk) := by
  let i := job p I A j
  let idle := fun (b : W) => encodeTuple [b,saved vk s]
  by_cases c0 : ch=0
  · simp only [answer,if_pos c0,PMF.pure_map]
    apply IDPrivatePortCases.constant _ _ _ _ _ _ _ _ fit
    intro v;cases b : s.1 <;> simp [IDPrivatePortLaw.resume,c0,b,emit,saved]
  by_cases c1 : ch=1
  · simp only [answer,if_neg c0,if_pos c1,PMF.pure_map]
    apply IDPrivatePortCases.constant _ _ _ _ _ _ _ _ fit
    intro v
    simp only [IDPrivatePortLaw.resume,if_neg c0,if_pos c1,emit,saved,IDPrivateHostSpace.begin_bank I j s inv]
    rfl
  by_cases phase : s.1=true
  · cases rd : readSlot (r:=r) q with
    | none =>
      simp only [answer,if_neg c0,if_neg c1,if_pos phase,rd,PMF.pure_map]
      have away : q≠encodeTuple [unary j,nth 1 q] := by
        intro h; have e := (IDMarkedDispatch.read_iff j q _).mpr h;rw [rd] at e;contradiction
      apply IDPrivatePortCases.constant _ _ _ _ _ _ _ _ fit
      intro v;simp only [IDPrivatePortLaw.resume,job,if_neg c0,if_neg c1,phase,ite_true,if_neg away,rd,
        Option.isSome_none,Bool.false_eq_true,ite_false,emit,saved]
    | some a =>
      obtain ⟨k,msg⟩ := a
      have orig := (IDMarkedDispatch.read_iff ..).mp rd
      by_cases eq : k=j
      · subst k
        simp only [answer,if_neg c0,if_neg c1,if_pos phase,rd,ite_true,PMF.pure_map]
        apply IDPrivatePortCases.constant _ _ _ _ _ _ _ _ fit
        intro v
        have same : q=encodeTuple [unary j,nth 1 q] := by rw [orig];simp [nth_tuple,List.getD]
        simp only [IDPrivatePortLaw.resume,job,if_neg c0,if_neg c1,phase,ite_true,if_pos same,emit,saved]
      · subst q
        have chs : ch=2 ∨ ch=3 := by omega
        simp only [answer,if_neg c0,if_neg c1,if_pos phase,rd,if_neg eq,PMF.map_comp]
        have e := IDPrivatePortCases.native s.2 k p I vk msg w i rfl rfl ch chs (Ne.symm eq)
          ((inv.2.2 k eq).trans phase) (inv.2.1 k).1 (phase ▸ fit)
        simpa only [phase,Function.comp_def,emit,saved,IDPrivatePortCases.wrap,state] using e
  · simp only [answer,if_neg c0,if_neg c1,if_neg phase,PMF.pure_map]
    apply IDPrivatePortCases.constant _ _ _ _ _ _ _ _ fit
    intro v;simp [IDPrivatePortLaw.resume,c0,c1,phase,emit,saved]
end Foundations.IDPrivateAnswers
