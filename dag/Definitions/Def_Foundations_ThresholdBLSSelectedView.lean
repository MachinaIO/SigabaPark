import Definitions.Def_Foundations_ThresholdBLSSelectedArithmetic
import Definitions.Def_Foundations_ThresholdBLSHiddenRender

/-! Build the exact grouped public view while retaining only the scalar tapes and owner
schedule required by the adaptive signing relay. -/
namespace Foundations.ThresholdBLSSelectedView
open SigabaNeo SigabaNeo.Tape.Prog Cslib Pairing ShamirRoot
open ThresholdBLSSource ThresholdBLSLinear ThresholdBLSRowTape ThresholdBLSStackTape ThresholdBLSStackProgram
open ThresholdBLSChoiceKernel ThresholdBLSSelectedArithmetic ThresholdBLSGroupReply
open PrimeShamirTapeSchemes (pack)
noncomputable def publicCmd : Cmd Inputs := ⟨fun _ => ThresholdBLSStackTape.fields [.get 13,.get 0],fun i _ =>
  closed (ThresholdBLSRuntimeGroups.machine (2*ThresholdBLSTwistPorts.pointSize i.P+1) i.owners i.rows)⟩
noncomputable def secretCmd : Cmd Inputs := ⟨fun _ => ThresholdBLSStackTape.fields [.get 15,.get 0,.get 12],fun i _ =>
  closed (ThresholdBLSHiddenGroupTape.machine (2*k i.P+1) i.owners i.rows)⟩
noncomputable def commands : List (Cmd Inputs) := [read (n:=5) (by decide) 0 0,publicCmd,read (n:=5) (by decide) 4 2,
  secretCmd,read (n:=5) (by decide) 3 4,read (n:=4) (by decide) 3 19]
def answer := ThresholdBLSStackTape.fields [ThresholdBLSStackTape.fields [.get 10,.get 18],.get 1,
  ThresholdBLSStackTape.fields [.get 0,.get 21,.get 4,.get 2]]
variable (i : Inputs) (c : Choice) (hd : c.d ≤ i.cols) (u r : Fin i.cols → F i.P) (a : F i.P)
noncomputable def publicView := ThresholdBLSSelection.grouped (i.counts c.n c.d) fun j =>
  i.P.val.g2 (i.mat c.n c.d j (a,localVector hd r+a • localVector hd u)).val
noncomputable def secrets := ThresholdBLSSelection.grouped (i.counts c.n c.d) fun j =>
  if j.1∈c.coalition then bits i.P (i.mat c.n c.d j (0,localVector hd r)) else []
noncomputable def view := encodeTuple [c.state,i.P.val.g2 a.val,publicView i c hd u r a,secrets i c hd r]
noncomputable def groupedRecord := ThresholdBLSRosterHandler.privateRecord i (i.counts c.n c.d) (i.mat c.n c.d)
  (localVector hd u) (localVector hd r) (view i c hd u r a)
theorem live (hr : (order (i.counts c.n c.d)).length ≤ i.rows) (j : Fin (order (i.counts c.n c.d)).length) :
    form i c (Fin.castLE hr j)=i.mat c.n c.d (row (i.counts c.n c.d) j) := by
  simp [form,ThresholdBLSRosterHandler.capped,row,List.getElem?_eq_getElem j.isLt]
theorem rendered (hn : c.n ≤ i.owners) (hr : (order (i.counts c.n c.d)).length ≤ i.rows) :
    (ThresholdBLSRuntimeGroups.machine (2*ThresholdBLSTwistPorts.pointSize i.P+1) i.owners i.rows).run
      (encodeTuple [sched i c,encodeTuple (List.ofFn (pub i c hd u r a))])=PMF.pure (publicView i c hd u r a) := by
  apply ThresholdBLSRosterRender.render (i.counts c.n c.d) _ _ hn hr _ _ (fun _ => ThresholdBLSTwistPorts.point_len ..)
  intro j;rw [live i c hr j];rfl
theorem disclosed (hn : c.n ≤ i.owners) (hr : (order (i.counts c.n c.d)).length ≤ i.rows) :
    (ThresholdBLSHiddenGroupTape.machine (2*k i.P+1) i.owners i.rows).run (encodeTuple [sched i c,
      ThresholdBLSShamirFinalize.shares i.P i.rows (vals i c hd 0 r),rejected i c])=PMF.pure (secrets i c hd r) := by
  let hide := fun j : ThresholdBLSSelection.Row (i.counts c.n c.d) => !decide (j.1∈c.coalition)
  have eq := ThresholdBLSHiddenRender.selected (i.counts c.n c.d) i.owners (k i.P) hn hr
    (fun j => bits i.P (vals i c hd 0 r j)) (fun j => bits i.P (i.mat c.n c.d j (0,localVector hd r))) hide
    (fun _ => by simp [bits]) (fun j => by unfold vals;rw [live i c hr j])
  convert eq using 1
  · rfl
  apply congrArg PMF.pure
  apply congrArg (ThresholdBLSSelection.grouped _)
  funext j;by_cases h : j.1∈c.coalition <;> simp [hide,h]
theorem install (hn : c.n ≤ i.owners) (hr : (order (i.counts c.n c.d)).length ≤ i.rows) :
    ∃ s,Steps i commands (afterState i c hd u r a) s ∧ answer.value s=groupedRecord i c hd u r a := by
  let b := vals i c hd 0 r
  let packet := ![encodeTuple (List.ofFn (pub i c hd u r a)),i.P.val.g2 a.val,slopeTape i c hd u,
    pack (k i.P) b,ThresholdBLSShamirFinalize.shares i.P i.rows b]
  let st := afterState i c hd u r a
  let final := push c.state (push (packet 3) (push (secrets i c hd r) (push (packet 4)
    (push (publicView i c hd u r a) (push (packet 0) st)))))
  refine ⟨final,?_,rfl⟩
  apply Steps.cons (read_valid (n:=5) (by decide) 0 0 i _ packet rfl)
  apply Steps.cons (y:=publicView i c hd u r a)
  · intro _ _;exact rendered i c hd u r a hn hr
  apply Steps.cons (read_valid (n:=5) (by decide) 4 2 i _ packet rfl)
  apply Steps.cons (y:=secrets i c hd r)
  · intro _ _;exact disclosed i c hd r hn hr
  apply Steps.cons (read_valid (n:=5) (by decide) 3 4 i _ packet rfl)
  apply Steps.cons (read_valid (n:=4) (by decide) 3 19 i _ ![List.replicate c.n true,List.replicate c.d true,c.bits,c.state] rfl)
  exact Steps.nil _
end Foundations.ThresholdBLSSelectedView
