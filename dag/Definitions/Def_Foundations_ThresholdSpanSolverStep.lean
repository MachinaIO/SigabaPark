import Definitions.Def_Foundations_ThresholdSpanRowBranch

/-! Forward reduction and reverse restoration around the solver for the
shortened system. An explicit status bit propagates inconsistency. -/
namespace Foundations.ThresholdSpanSolverStep
open SigabaNeo SigabaNeo.Lattices.Algo Cslib CurveField RSAHashStages RSAHashWires ShamirRoot
open ThresholdSpanPackedRows ThresholdSpanEliminate
open PrimeShamirTapeSchemes (pack)
variable {q m n : ℕ} [Fact q.Prime]
def output (ok : Bool) (x : Fin n → ZMod q) := encodeTuple [[ok],pack (W q) x]
def outSize (q n : ℕ) := bytes [1,W q*n]
theorem length (ok : Bool) (x : Fin n → ZMod q) : (output ok x).length=outSize q n := by simp [output,outSize,enc_len]
def agrees (rs : Fin m → Row (ZMod q) n) (ok : Bool) (x : Fin n → ZMod q) :=
  solve (List.ofFn rs)=if ok then some x else none
def Runs (s : Stage) (rs : Fin m → Row (ZMod q) n) := ∃ ok x,
  s.M.run (encodeTuple [data rs])=PMF.pure (output ok x) ∧ agrees rs ok x
def zeros (q n : ℕ) := pack (W q) (fun _ : Fin n => (0 : ZMod q))
noncomputable def constant (q m n : ℕ) (ok : Bool) :=
  route (dims q m n) (tuple [.literal [ok],.literal (zeros q n)])
theorem constant_run (rs : Fin m → Row (ZMod q) n) (ok : Bool) :
    (constant q m n ok).M.run (encodeTuple [data rs])=PMF.pure (output ok (fun _ : Fin n => (0 : ZMod q))) := by
  rw [constant,route_run _ _ _ (by simp [dims,data])]
  simp [eval_tuple,eval,zeros,output]
def restoreArg (q m n : ℕ) := tuple [headCoeff q m n 2,.reg 1,headRhs q m n 2]
noncomputable def pivotStep (q : ℕ) [Fact q.Prime] (m : ℕ) (j : Fin n) (sub : Stage) :=
  let w := W q
  let ks := dims q (m+1) n
  let more := 1::w*n::ks
  seq (save ks (tuple [.reg 0]) (seq (pass q m j) sub))
    (seq (route (outSize q n::ks) (.cat (.reg 0) (.framed (.reg 1))))
      (seq (save more (restoreArg q m n) (ThresholdSpanRestoreTape.machine q j))
        (route (w*n::more) (tuple [.reg 1,.reg 0]))))

theorem pivot_run (rs : Fin (m+1) → Row (ZMod q) n) (j : Fin n) (sub : Stage) (hn : (rs 0).1 j≠0)
    (ok : Bool) (x : Fin n → ZMod q)
    (hs : sub.M.run (encodeTuple [data (fun i => reduce (rs 0) j (rs i.succ))])=PMF.pure (output ok x)) :
    (pivotStep q m j sub).M.run (encodeTuple [data rs])=PMF.pure (output ok (ThresholdSpanReverseStack.restore x (rs 0,j))) := by
  let ws := [data rs]
  let ks := dims q (m+1) n
  let y := ThresholdSpanReverseStack.restore x (rs 0,j)
  have layout : ws.map List.length=ks := by simp [ws,ks,dims,data]
  have reduction := pass_run rs j hn
  have s := save_run ks (tuple [.reg 0]) (seq (pass q m j) sub) ws (output ok x) layout (by
    simpa [ws,eval_tuple,eval] using (followed _ sub _ _ reduction).trans hs)
  have spread := route_run (outSize q n::ks) (.cat (.reg 0) (.framed (.reg 1))) (output ok x::ws) (by simp [layout,length])
  change _=PMF.pure (output ok x++Turing.MultiTapeTM.frame (data rs)) at spread
  have flat : output ok x++Turing.MultiTapeTM.frame (data rs)=encodeTuple [[ok],pack (W q) x,data rs] := by
    simp [output,SigabaNeo.Tape.Prog.encodeTuple_cons,SigabaNeo.Tape.Prog.encodeTuple_nil,List.append_assoc]
  rw [flat] at spread
  let fs := [[ok],pack (W q) x,data rs]
  let more := 1::W q*n::ks
  have measured : fs.map List.length=more := by simp [fs,more,ks,dims,data]
  have ex := extracted rs fs 2 rfl
  have arg : eval id (encodeTuple fs) fs (restoreArg q m n)=encodeTuple [pack (W q) (rs 0).1,pack (W q) x,word q (rs 0).2.val] := by
    simp only [restoreArg,eval_tuple,List.map_cons,List.map_nil,ex.2.1,ex.2.2.1];rfl
  have restored := save_run more (restoreArg q m n) (ThresholdSpanRestoreTape.machine q j) fs (pack (W q) y) measured
    (arg ▸ ThresholdSpanRestoreTape.run (rs 0) x j hn)
  have rt := route_run (W q*n::more) (tuple [.reg 1,.reg 0]) (pack (W q) y::fs) (by simp [measured])
  rw [pivotStep,followed _ _ _ _ s,followed _ _ _ _ spread,followed _ _ _ _ restored,rt]
  simp [fs,y,eval_tuple,eval,output]
end Foundations.ThresholdSpanSolverStep
