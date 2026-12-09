import Definitions.Def_Foundations_ThresholdBLSRosterHandler
import Definitions.Def_Foundations_ThresholdBLSGroupSlopes

/-! Extract the capped kernel and compute the slope and offset tapes for the selected
shape using the same matrix supplied on the input tape. -/
namespace Foundations.ThresholdBLSSelectedArithmetic
open SigabaNeo SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Pairing ShamirRoot
open ThresholdBLSLinear ThresholdBLSSource ThresholdBLSStackTape ThresholdBLSStackProgram
open ThresholdBLSChoiceKernel ThresholdBLSRowTape
open PrimeShamirTapeSchemes (pack)
abbrev width (i : Inputs) := CurveField.W i.P.val.q
theorem room (i : Inputs) : 2*i.P.val.q≤2^(width i) := by
  have h := Nat.lt_size_self i.P.val.q
  change 2*i.P.val.q≤2^(i.P.val.q.size+1);rw [pow_succ];omega
theorem sameWidth (i : Inputs) : ThresholdBLSSetupMatrix.wordWidth i.P=width i := ThresholdBLSAccountSetup.widths _
noncomputable def dotCmd (m v : Slot) (negOne : Bool) : Cmd Inputs := ⟨fun i =>
  ThresholdBLSStackTape.fields [.get m,.cat (.get v) (.lit (toBits (width i) (if negOne then (-1:F i.P).val else 0)))],
  fun i _ => closed (ThresholdBLSRuntimeMatrix.machine i.P.val.q (width i) i.rows (i.cols+1))⟩
noncomputable def narrow : Cmd Inputs := ⟨fun _ => .get 0,fun i _ => ThresholdBLSGroupSlopes.finish i.P i.rows⟩
noncomputable def before : List (Cmd Inputs) := [read (n:=2) (by decide) 1 0,dotCmd 5 0 true,narrow]
noncomputable def form (i : Inputs) (c : Choice) :=
  ThresholdBLSRosterHandler.capped i (i.counts c.n c.d) (i.mat c.n c.d)
def localVector {i : Inputs} {c : Choice} (hd : c.d ≤ i.cols) (x : Fin i.cols → F i.P) := ThresholdBLSRectangularKernel.restrict hd x
noncomputable def vals (i : Inputs) (c : Choice) (hd : c.d ≤ i.cols) (a : F i.P) (x : Fin i.cols → F i.P) :=
  fun j => form i c j (a,localVector hd x)
theorem eval (i : Inputs) (c : Choice) (hd : c.d ≤ i.cols) (a : F i.P) (x : Fin i.cols → F i.P) :
    (ThresholdBLSRuntimeMatrix.machine i.P.val.q (width i) i.rows (i.cols+1)).run
      (encodeTuple [dense i c,pack (width i) x++toBits (width i) (-a).val])=PMF.pure (pack (width i) (vals i c hd a x)) := by
  rw [dense,ThresholdBLSPackedRows.evaluate _ _ _ (room i) hd a x]
  congr 2;funext j
  unfold ThresholdBLSPackedRows.values vals form ThresholdBLSRosterHandler.capped
  cases (ThresholdBLSGroupReply.order (i.counts c.n c.d))[j.val]? <;> rfl
noncomputable def preState (i : Inputs) (c : Choice) (pk : W) (hd : c.d ≤ i.cols) (u : Fin i.cols → F i.P) :=
  push (pack (k i.P) (vals i c hd 1 u)) (push (pack (width i) (vals i c hd 1 u))
    (push (pack (width i) u) (ready i c pk (ThresholdSpanSolverStep.output true u))))
theorem pre (i : Inputs) (c : Choice) (pk : W) (hd : c.d ≤ i.cols) (u : Fin i.cols → F i.P) :
    Steps i before (ready i c pk (ThresholdSpanSolverStep.output true u)) (preState i c pk hd u) := by
  apply Steps.cons (read_valid (n:=2) (by decide) 1 0 i _ ![[true],pack (width i) u] rfl)
  apply Steps.cons (y:=pack (width i) (vals i c hd 1 u))
  · intro _ _;exact eval i c hd 1 u
  apply Steps.cons (y:=pack (k i.P) (vals i c hd 1 u))
  · intro _ _;exact ThresholdBLSGroupSlopes.finish_run i.P (vals i c hd 1 u)
  exact Steps.nil _
noncomputable def sample (t : ℕ) (i : Inputs) := ThresholdBLSMaskTape.machine i.P t i.cols (ThresholdBLSSetupMatrix.resize i.P i.cols).M
theorem sample_run (t : ℕ) (i : Inputs) (x : W) : (sample t i).run x=
    (ThresholdBLSCoins.vector i.P t).map (fun r : Fin i.cols → F i.P => pack (width i) r) := by
  rw [sample,ThresholdBLSMaskTape.run,←PMF.bind_pure_comp]
  exact congrArg (PMF.bind _) (funext fun r => (ThresholdBLSSetupMatrix.resize_run i.P r).trans (by rw [sameWidth]; rfl))
noncomputable def commit : Cmd Inputs := ⟨fun _ => ThresholdBLSStackTape.fields [.get 0,.get 13,.get 2],
  fun i _ => ThresholdBLSRuntimeCommit.machine i.P i.rows⟩
noncomputable def compact : Cmd Inputs := ⟨fun _ => .get 0,fun i _ => ThresholdBLSShamirFinalize.compact i.P i.rows⟩
noncomputable def after : List (Cmd Inputs) := [dotCmd 8 0 false,commit,compact]
noncomputable def offsetTape (i : Inputs) (c : Choice) (hd : c.d ≤ i.cols) (r : Fin i.cols → F i.P) :=
  pack (width i) (vals i c hd 0 r)
noncomputable def slopeTape (i : Inputs) (c : Choice) (hd : c.d ≤ i.cols) (u : Fin i.cols → F i.P) :=
  pack (k i.P) (vals i c hd 1 u)
noncomputable def pub (i : Inputs) (c : Choice) (hd : c.d ≤ i.cols) (u r : Fin i.cols → F i.P) (a : F i.P) :=
  fun j => i.P.val.g2 (form i c j (a,localVector hd r+a • localVector hd u)).val
noncomputable def bundle (i : Inputs) (c : Choice) (hd : c.d ≤ i.cols) (u r : Fin i.cols → F i.P) (a : F i.P) :=
  ThresholdBLSShamirFinalize.packet i.P i.rows (pub i c hd u r a) (i.P.val.g2 a.val) (slopeTape i c hd u) (vals i c hd 0 r)
noncomputable def afterState (i : Inputs) (c : Choice) (hd : c.d ≤ i.cols) (u r : Fin i.cols → F i.P) (a : F i.P) :=
  let pk := i.P.val.g2 a.val
  let b := offsetTape i c hd r
  let v := pub i c hd u r a
  push (bundle i c hd u r a) (push (encodeTuple [encodeTuple (List.ofFn v),b,pk,slopeTape i c hd u])
    (push b (push (pack (width i) r) (preState i c pk hd u))))
theorem post (i : Inputs) (c : Choice) (hd : c.d ≤ i.cols) (u r : Fin i.cols → F i.P) (a : F i.P) :
    Steps i after (push (pack (width i) r) (preState i c (i.P.val.g2 a.val) hd u)) (afterState i c hd u r a) := by
  apply Steps.cons (y:=offsetTape i c hd r)
  · intro _ _;change (ThresholdBLSRuntimeMatrix.machine i.P.val.q (width i) i.rows (i.cols+1)).run (encodeTuple [dense i c,pack (width i) r++toBits (width i) 0])=_
    simpa only [offsetTape,neg_zero,ZMod.val_zero] using eval i c hd 0 r
  apply Steps.cons (y:=encodeTuple [encodeTuple (List.ofFn (pub i c hd u r a)),offsetTape i c hd r,i.P.val.g2 a.val,slopeTape i c hd u])
  · intro _ _
    change (ThresholdBLSRuntimeCommit.machine i.P i.rows).M.run (encodeTuple [offsetTape i c hd r,i.P.val.g2 a.val,slopeTape i c hd u])=_
    have h := ThresholdBLSRuntimeCommit.run i.P i.rows (form i c) (localVector hd u) (localVector hd r) a
    dsimp only at h
    rw [sameWidth] at h
    exact h
  apply Steps.cons (y:=bundle i c hd u r a)
  · intro _ _
    change (ThresholdBLSShamirFinalize.compact i.P i.rows).M.run (encodeTuple [encodeTuple (List.ofFn (pub i c hd u r a)),offsetTape i c hd r,i.P.val.g2 a.val,slopeTape i c hd u])=_
    simpa only [offsetTape,bundle,sameWidth] using ThresholdBLSShamirFinalize.compact_run i.P i.rows (pub i c hd u r a) (i.P.val.g2 a.val) (slopeTape i c hd u)
      (vals i c hd 0 r) (fun _ => ThresholdBLSTwistPorts.point_len ..) (ThresholdBLSTwistPorts.point_len ..) (by simp [slopeTape])
  exact Steps.nil _
end Foundations.ThresholdBLSSelectedArithmetic
