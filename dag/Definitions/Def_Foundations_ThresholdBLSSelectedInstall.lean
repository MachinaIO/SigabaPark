import Definitions.Def_Foundations_ThresholdBLSSelectedView
import Definitions.Def_Foundations_ThresholdBLSSelectTape

/-! A single installer runs the adversary's original selector, solves its chosen system,
samples a capped mask, and commits to and discloses the selected roster. -/
namespace Foundations.ThresholdBLSSelectedInstall
open SigabaNeo SigabaNeo.Tape.Prog Cslib Pairing ShamirRoot ThresholdBLSLinear ThresholdBLSSource
open ThresholdBLSStackTape ThresholdBLSStackProgram ThresholdBLSChoiceKernel ThresholdBLSSelectedArithmetic
open Cascade.PacketChain
theorem appendSteps {i : Inputs} {cs ds : List (Cmd Inputs)} {s t u : State} (h : Steps i cs s t) (k : Steps i ds t u) :
    Steps i (cs++ds) s u := by
  induction h with
  | nil => exact k
  | cons ok _ ih => exact Steps.cons ok (ih k)
def save := ThresholdBLSStackTape.fields (List.ofFn (fun j : Slot => Term.get j))
theorem saved (s : State) : save.value s=store s := by simp [save,store,value_fields,List.map_ofFn,Function.comp_def,Term.value]
noncomputable def prepare (i : Inputs) (B : ℕ) := chain (init B) (compile i save (ThresholdBLSChoiceKernel.commands++before))
noncomputable def draw (i : Inputs) (t B : ℕ) := call B (.lit []) fun _ => closed (sample t i)
noncomputable def finish (i : Inputs) := compile i ThresholdBLSSelectedView.answer (after++ThresholdBLSSelectedView.commands)
noncomputable def selected (i : Inputs) (t B : ℕ) := chain (prepare i B) (fun L => chain (draw i t L) (finish i))
noncomputable def selector (i : Inputs) (A : Adversary) (x : W) := closed
  (ThresholdBLSSelectTape.machine A.select x (ThresholdBLSTwistPorts.pointSize i.P)).M
noncomputable def machine (i : Inputs) (A : Adversary) (x : W) (t : ℕ) := (chain (selector i A x) (selected i t)).M
theorem run (i : Inputs) (c : Choice) (a : F i.P) (t B : ℕ)
    (hn : c.n ≤ i.owners) (hd : c.d ≤ i.cols) (hr : (ns i c).sum ≤ i.rows) (hb : c.bits.length=c.n)
    (fit : (encodeTuple [c.word,i.P.val.g2 a.val]).length≤B)
    (deny : ¬ThresholdSpanSharing.accepts (i.mat c.n c.d) (ThresholdBLSSpan.rows Sigma.fst c.coalition)) :
    ∃ u : Fin i.cols → F i.P,(selected i t B).M.run (encodeTuple [c.word,i.P.val.g2 a.val])=
      (ThresholdBLSCoins.vector i.P t).map (fun r => ThresholdBLSSelectedView.groupedRecord i c hd u r a) ∧
      ∀ j : ThresholdBLSSelection.Row (i.counts c.n c.d),j.1∈c.coalition → i.mat c.n c.d j (1,localVector hd u)=0 := by
  let pk := i.P.val.g2 a.val
  obtain ⟨u,sk,hide⟩ := steps i c pk hn hd hr hb deny
  refine ⟨u,?_,hide⟩
  let s := preState i c pk hd u
  have prelaw : (prepare i B).M.run (encodeTuple [c.word,pk])=PMF.pure (store s) := by
    apply pure_chain _ _ _ _ (init_run B c.word pk fit)
    intro bound
    exact (ThresholdBLSStackProgram.run i save _ _ s (appendSteps sk (pre i c pk hd u)) _ bound).trans (congrArg PMF.pure (saved s))
  apply pure_chain _ _ _ _ prelaw
  intro bound
  let v := fun r : Fin i.cols → F i.P => push (PrimeShamirTapeSchemes.pack (width i) r) s
  have drawlaw := call_run (prepare i B).bound (.lit []) (fun _ => closed (sample t i)) s (ThresholdBLSCoins.vector i.P t)
    (fun r : Fin i.cols → F i.P => PrimeShamirTapeSchemes.pack (width i) r) bound (fun _ _ => sample_run t i [])
  rw [←PMF.bind_pure_comp]
  apply map_chain _ _ _ _ (store ∘ v) drawlaw
  intro r _ fit'
  obtain ⟨q,sf,out⟩ := ThresholdBLSSelectedView.install i c hd u r a hn (by simpa [ns,ThresholdBLSGroupReply.length_order] using hr)
  exact (ThresholdBLSStackProgram.run i ThresholdBLSSelectedView.answer _ _ q
    (appendSteps (post i c hd u r a) sf) _ fit').trans (congrArg PMF.pure out)

theorem selectBind {X : Type} (a : Stage) (b : ℕ → Stage) (pk : W) (μ : PMF X) (out : X → W)
    (h : a.M.run pk=μ.map out) :
    (chain a b).M.run pk=μ.bind (fun x => (b a.bound).M.run (out x)) := by
  rw [chain,ShamirRoot.seq,Machine.run_andThenLin,h,PMF.bind_map];rfl

set_option maxHeartbeats 1000000 in
theorem law (i : Inputs) (A : Adversary) (x : W) (t : ℕ) (a : F i.P) :
    (machine i A x t).run (i.P.val.g2 a.val)=(A.select.run x).bind fun raw =>
      (selected i t (selector i A x).bound).M.run (encodeTuple [raw,i.P.val.g2 a.val]) := by
  apply selectBind (selector i A x) (selected i t) _ (A.select.run x) (fun raw => encodeTuple [raw,i.P.val.g2 a.val])
  exact ThresholdBLSSelectTape.run A.select x _ _ (ThresholdBLSTwistPorts.point_len ..)
end Foundations.ThresholdBLSSelectedInstall
