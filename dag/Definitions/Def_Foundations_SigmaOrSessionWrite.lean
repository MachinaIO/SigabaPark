import Definitions.Def_Foundations_SigmaActiveFiveBank
import Definitions.Def_Foundations_SigmaOrClosedProver

/-! Native session updates for the planted OR prover. Opening returns the
encoded handle and commitment and appends the private state to the current
bank. Closing writes a spent slot between the saved bank segments and
returns only the response. Inputs include the prepared Sigma requests. -/
namespace Foundations.SigmaOrSessionWrite
open SigabaNeo SigabaNeo.Tape.Prog Cslib GQTape ShamirRoot RSAHashWires RSAHashStages SigmaShares SigmaAndABI
open SigmaActiveFiveGame
abbrev Word := List Bool
def openExpr (t s : ℕ) := tuple [tuple [.reg 3,firstField 0 t],
  .cat (.literal [false]) (.cat (.reg 2) (.framed (.cat (.literal [true]) (secondField 0 t s))))]
noncomputable def opening (M : Machine) (rq bankLen idx t s : ℕ) :=
  seq (save [rq,bankLen,idx] (.reg 0) (SigmaParallel.stage M))
    (route [limbs2 t s,rq,bankLen,idx] (openExpr t s))
def closeExpr (z : ℕ) := tuple [.payload z (.reg 0),.cat (.literal [false])
  (.cat (.reg 2) (.cat (.framed (.literal [])) (.reg 3)))]
noncomputable def closing (M : Machine) (rq pre post z : ℕ) :=
  seq (save [rq,pre,post] (.reg 0) (SigmaParallel.stage M)) (route [2*z+1,rq,pre,post] (closeExpr z))
theorem snoc (ss : Bank) (v : Word) : pack (ss++[some v])=pack ss++Turing.MultiTapeTM.frame (true::v) := by
  simp [pack,tag,encodeTuple, List.flatMap_append]
theorem open_run (M : Machine) (rq : Word) (ss : Bank) (t s : ℕ) (D : PMF (Word × Word))
    (run : M.run rq=D.map (fun a => encodeTuple [a.1,a.2]))
    (sizes : ∀ a∈D.support,a.1.length=t ∧ a.2.length=s) :
    (opening M rq.length (pack ss).length ss.length t s).M.run
      (encodeTuple [rq,pack ss,unary ss.length])=
      D.map (fun a => encodeTuple [encodeTuple [unary ss.length,a.1],false::pack (ss++[some a.2])]) := by
  let ws := [rq,pack ss,unary ss.length]
  have start := save_law [rq.length,(pack ss).length,ss.length] (.reg 0) (SigmaParallel.stage M) ws (by simp [ws,unary])
  change _=(M.run rq).map _ at start
  rw [opening,ShamirRoot.seq,Machine.run_andThenLin,start,run,PMF.bind_map,PMF.bind_map,←PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro a ha
  obtain ⟨ht,hs⟩ := sizes a ha
  let data := encodeTuple [a.1,a.2]::ws
  have H := route_run [limbs2 t s,rq.length,(pack ss).length,ss.length] (openExpr t s) data
    (by simp [data,ws,unary,encodeTuple_cons,encodeTuple_nil,limbs2,ht,hs];omega)
  apply H.trans
  have fst := firstField_eval data 0 a.1 a.2 rfl
  have snd := secondField_eval data 0 a.1 a.2 rfl
  rw [ht] at fst snd
  rw [hs] at snd
  simp only [openExpr,eval_tuple,List.map_cons,List.map_nil,fst,snd]
  simp [data,ws] at snd
  simp [data,ws,eval,snoc,frame_id,snd]
theorem close_run (M : Machine) (rq : Word) (l r : Bank) (width : ℕ) (D : PMF Word)
    (run : M.run rq=D.map (fun z => encodeTuple [z]))
    (sizes : ∀ z∈D.support,z.length=width) :
    (closing M rq.length (pack l).length (pack r).length width).M.run
      (encodeTuple [rq,pack l,pack r])=
      D.map (fun z => encodeTuple [z,false::pack (l++none::r)]) := by
  let ws := [rq,pack l,pack r]
  have start := save_law [rq.length,(pack l).length,(pack r).length] (.reg 0) (SigmaParallel.stage M) ws rfl
  change _=(M.run rq).map _ at start
  rw [closing,ShamirRoot.seq,Machine.run_andThenLin,start,run,PMF.bind_map,PMF.bind_map,←PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro z hz
  have wz := sizes z hz
  let data := encodeTuple [z]::ws
  have H := route_run [2*width+1,rq.length,(pack l).length,(pack r).length] (closeExpr width) data
    (by simp [data,ws,encodeTuple_cons,encodeTuple_nil,wz])
  apply H.trans
  have proj : payload false z.length (encodeTuple [z])=z := by
    simp only [encodeTuple_cons,encodeTuple_nil,payload_frame]
  simp [closeExpr,eval_tuple,eval,data,ws,←wz,encodeTuple_cons,encodeTuple_nil,payload_frame,
    frame_id,pack,tag,encodeTuple,List.flatMap_append] <;> simpa [pack,tag,encodeTuple,List.flatMap_append] using congrArg (fun u => PMF.pure (encodeTuple [u,false::pack (l++none::r)])) proj
noncomputable def plantedOpen (A : Interface) (pw h rq b i t s : ℕ) :=
  opening (SigmaOrClosedProver.commit A A pw h).M rq b i t s
noncomputable def plantedClose (A : Interface) (pw h rq l r z : ℕ) :=
  closing (SigmaOrClosedProver.respond A A pw h).M rq l r z
end Foundations.SigmaOrSessionWrite
