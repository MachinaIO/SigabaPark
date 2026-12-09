import Definitions.Def_Foundations_CramerShoup_RedQueryState
import Definitions.Def_Foundations_CramerShoup_RedMessageSelect

/-! # Local message selection inside a running encryption query -/
namespace Foundations.CSM.SelectCall
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing PacketCode FieldPath
variable (C : CramerShoup.Comp)

def requests : List Instr := [fieldAt 3 0 0,fieldAt 4 0 1,.frame 5 4,.tuple 1 [5,3]]

theorem scan_single (n : ℕ) (w : Word) (h : w.length < n) : scan n (MultiTapeTM.frame w) = (w,[]) := by
  simpa only [List.append_nil] using scan_frame w [] n h

macro "packet_eval" : tactic => `(tactic|
  simp (config := {maxSteps := 200000}) only [PacketCode.eval,PacketCode.fieldAt,PacketCode.copy,
    PacketCode.tuple,PacketCode.target,PacketCode.value,FieldPath.field,FieldPath.dropFields,
    List.replicate_succ,List.replicate_zero,List.nil_append,List.cons_append,List.map_cons,List.map_nil,
    PacketCode.reg,Function.update_self,Function.update_of_ne,FieldPath.follow,List.append_nil,
    inputStore] <;> try rfl)

theorem requests_run (s q : Word) (hs : s.length < nn C) (hq : q.length < Nb C) :
    (machine C requests).run (encodeTuple [s,q]) = PMF.pure (encodeTuple [MultiTapeTM.frame q,s]) := by
  have hN : q.length < nn C := by unfold nn; omega
  have hf : (MultiTapeTM.frame q).length ≤ nn C := by rw [length_frame]; unfold nn; omega
  rw [PacketCode.run]
  · unfold requests
    simp [eval,fieldAt,reg,target,value,field,follow,inputStore,encodeTuple_cons,encodeTuple_nil,scan_frame,scan_single,
      List.take_of_length_le hs.le,List.take_of_length_le hN.le,List.take_of_length_le hf,hs,hN]
  · simp [encodeTuple_cons,encodeTuple_nil]; omega

theorem bounded_requests : Bounded (fun C _ => machine C requests) := by
  apply boundedCode _ 1000
  intro C; unfold requests; packet_weight

noncomputable def choose (b : Bool) := (machine C requests).andThenLin
  (Carry.onFirst ((MessageSelect.parser C b).machine C) (nn C))

noncomputable def selected (b : Bool) (q : Word) :=
  MessageSelect.chosen b (EtMM.parseW (encFinset C.p.msgLens).length C.p.msgLens q)

theorem bounded_choose (b : Bool) : Bounded (fun C _ => choose C b) :=
  Bounded.seq bounded_requests (bounded_carry (MessageSelect.bounded b))

theorem run_choose (b : Bool) (s q : Word) (hs : s.length < nn C) (hq : q.length < Nb C)
    (hI : (encodeTuple [MultiTapeTM.frame q,s]).length ≤ nn C) :
    (choose C b).run (encodeTuple [s,q]) = PMF.pure (encodeTuple [selected C b q,s]) := by
  rw [choose,Machine.run_andThenLin,requests_run C s q hs hq,PMF.pure_bind,encodeTuple_cons,
    Carry.run_onFirst _ _ _ _ (by simpa only [encodeTuple_cons] using hI),MessageSelect.output C b q hq]
  simp [selected,encodeTuple_cons]

end Foundations.CSM.SelectCall
