import Definitions.Def_Foundations_FSAdaptiveRelationInput
import Definitions.Def_Foundations_Cascade_PacketRoute

/-! # Checked non-pivot proof service for the adaptive ROM hybrid
The local relation checker sees the submitted witness/statement request. The
proof procedure receives the whole request and serialized table. For an
invalid request, the final tape returns an empty proof and restores the old
table regardless of all coins and bytes produced by the procedure. For valid
requests its output law is preserved in both local transcript worlds. -/
set_option maxRecDepth 4096
namespace Foundations.FSAdaptiveSimService
open Cslib SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog ROM SigmaProtocol FSAdaptiveHybrid FiatShamirROMProgramming
open Yao.PrepWriter Cascade.PacketRoute ShamirRoot GlueP ElGamalM
def prepare (n : ℕ) := tuple [field n 1,tuple [field n 1,field n 2],tuple [lit [],field n 2]]
def swap (n : ℕ) := tuple [field n 2,field n 1,field n 3]
def choose (n : ℕ) := test 2 0 (field n 1) (field n 3)
def room (n : ℕ) := 32*(n+1)
noncomputable def machine (C M : Machine) (n : ℕ) :=
  (route (room n) [1,2] (prepare n)).M.andThenLin ((Carry.onFirst C (room n)).andThenLin
    ((route (room n) [1,2,3] (swap (room n))).M.andThenLin ((Carry.onFirst M (room n)).andThenLin
      (route (room n) [1,2,3] (choose (room n))).M)))
def output (r : ROM.Word × ROM.State) := encodeTuple [r.1,FSCacheTape.wire r.2.table]
theorem raw (C M : Machine) (n : ℕ) (w table : ROM.Word) (ok : Bool)
    (cw : C.run w=PMF.pure [ok]) (hw : w.length≤n) (ht : table.length≤n) (hm : M.time≤n) :
    let arg := encodeTuple [w,table]
    let no := encodeTuple [[],table]
    (machine C M n).run arg=(M.run arg).map (fun a => if ok then a else no) := by
  intro arg no
  let N := room n
  have argFit : arg.length≤N := by simp [N,room,arg,encodeTuple_cons,encodeTuple_nil];omega
  have noFit : no.length≤N := by simp [N,room,no,encodeTuple_cons,encodeTuple_nil];omega
  have first : (route N [1,2] (prepare n)).M.run arg=PMF.pure (encodeTuple [w,arg,no]) := by
    rw [route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl argFit]
    simp (config:={decide:=true}) [prepare,value_tuple,field,slice,lit,env,port,ld,updApp,Function.update_apply,arg,no,
      List.take_of_length_le hw,List.take_of_length_le ht]
  have query : (Carry.onFirst C N).run (encodeTuple [w,arg,no])=PMF.pure (encodeTuple [[ok],arg,no]) := by
    rw [encodeTuple_cons,Carry.run_onFirst _ _ _ _ (by simp [arg,no,N,room,encodeTuple_cons,encodeTuple_nil];omega),cw,PMF.pure_map]
    rfl
  have move : (route N [1,2,3] (swap N)).M.run (encodeTuple [[ok],arg,no])=PMF.pure (encodeTuple [arg,[ok],no]) := by
    rw [route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl
      (by simp [arg,no,N,room,encodeTuple_cons,encodeTuple_nil];omega)]
    have bit : [ok].length≤N := by simp [N,room];omega
    simp (config:={decide:=true}) [swap,value_tuple,field,slice,env,port,ld,updApp,Function.update_apply,
      List.take_of_length_le argFit,List.take_of_length_le bit,List.take_of_length_le noFit]
  rw [machine,Machine.run_andThenLin,first,PMF.pure_bind,Machine.run_andThenLin,query,PMF.pure_bind,
    Machine.run_andThenLin,move,PMF.pure_bind,Machine.run_andThenLin,encodeTuple_cons,Carry.run_onFirst _ _ _ _
      (by simp [arg,no,N,room,encodeTuple_cons,encodeTuple_nil];omega),PMF.bind_map,←PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support;intro a ha
  have hb := (MLoop.length_le_time_of_mem_run M arg a ha).trans hm
  change (route N [1,2,3] (choose N)).M.run (encodeTuple [a,[ok],no])=PMF.pure (if ok then a else no)
  rw [route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl
    (by simp [no,N,room,encodeTuple_cons,encodeTuple_nil];omega)]
  have afit : a.length≤N := by unfold N room;omega
  cases ok <;> simp (config:={decide:=true}) [choose,Yao.PrepWriter.test,hd,field,slice,env,port,ld,updApp,Function.update_apply,
    List.take_of_length_le afit,List.take_of_length_le noFit]
theorem law (R : Relation) (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig) (h : ROM.Params)
    (early : Bool) (C M : Machine) (n : ℕ) (w : ROM.Word) (s : ROM.State)
    (valid : C.run w=PMF.pure [(request R w).isSome]) (hw : w.length≤n)
    (ht : (FSCacheTape.wire s.table).length≤n) (hm : M.time≤n)
    (onValid : ∀ x y,request R w=some (x,y) →
      M.run (encodeTuple [w,FSCacheTape.wire s.table])=
        (if early then simulated p I y s (R.encY y) else programmed p I x y s (R.encY y)).map output) :
    (machine C M n).run (encodeTuple [w,FSCacheTape.wire s.table])=
      (kernel R p I h early (0,w) s).map output := by
  rw [raw C M n w _ _ valid hw ht hm]
  cases eq : request R w with
  | none =>
    simp only [kernel,ite_true,eq,Option.isSome_none,Bool.false_eq_true,ite_false,PMF.pure_map,output]
    exact PMF.bind_const ..
  | some xy =>
    obtain ⟨x,y⟩ := xy
    have ident {α : Type} (μ : PMF α) : μ.map (fun a => a)=μ := PMF.map_id _
    simpa [kernel,eq,ident] using onValid x y eq
end Foundations.FSAdaptiveSimService
