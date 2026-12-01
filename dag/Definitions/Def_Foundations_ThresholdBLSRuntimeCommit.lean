import Definitions.Def_Foundations_ThresholdBLSSetupTape

/-! Compute every public share commitment from a runtime vector of slopes, the ordinary challenge and independently sampled offsets. -/
namespace Foundations.ThresholdBLSRuntimeCommit
open SigabaNeo SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Pairing ThresholdBLSLinear ThresholdBLSRowTape
open RSAHashWires RSAHashStages ShamirRoot ThresholdBLSTwistPorts ThresholdBLSVectors ThresholdBLSEmbedding
open PrimeShamirTapeSchemes (pack)
variable (P : Certified.Params) (N : ℕ)
def layout := [ThresholdBLSSetupMatrix.wordWidth P*N,pointSize P,k P*N]
def args := tuple [.reg 2,.reg 1,ThresholdBLSSetupTape.compact P (N:=N),.literal (P.val.encTwist P.val.gen2)]
noncomputable def machine :=
  let keys := ThresholdBLSRowBatch.batch P N (pointSize P) (g2 P).M
  save (layout P N) (args P N) ⟨keys,keys.cost,le_rfl⟩
theorem compact (a : Fin N → F P) (pk c : W) :
    let ws := [pack (ThresholdBLSSetupMatrix.wordWidth P) a,pk,c]
    eval id (encodeTuple ws) ws (ThresholdBLSSetupTape.compact P (N:=N))=pack (k P) a := by
  intro ws
  have h := ThresholdBLSSetupTape.compact_run P a pk
  simp only [ThresholdBLSSetupTape.compact,ThresholdBLSMaskWords.eval_concat,List.map_ofFn,
    Function.comp_def,ThresholdBLSSetupTape.compactOne,eval,ws,List.getElem?_cons_zero,Option.getD_some] at h ⊢
  exact h

theorem run {d : ℕ} (mat : Fin N → ThresholdSpanSharing.Form (F P) (Fin d → F P)) (u r : Fin d → F P) (a : F P) :
    let b := pack (ThresholdBLSSetupMatrix.wordWidth P) (offset P mat r)
    let pk := P.val.g2 a.val
    let c := pack (k P) (slope P mat u)
    (machine P N).M.run (encodeTuple [b,pk,c])=PMF.pure (encodeTuple
      [encodeTuple (List.ofFn fun i => P.val.g2 (mat i (a,r+a • u)).val),b,pk,c]) := by
  intro b pk c
  let ws := [b,pk,c]
  have len : ws.map List.length=layout P N := by simp [ws,layout,b,pk,c,show (P.val.g2 a.val).length=pointSize P from point_len ..]
  have ar : eval id (encodeTuple ws) ws (args P N)=encodeTuple [c,pk,pack (k P) (offset P mat r),P.val.encTwist P.val.gen2] := by
    simp [args,eval,ws,b,compact]
  apply save_run _ _ _ ws _ len
  rw [ar]
  exact public_vector P mat u r a

end Foundations.ThresholdBLSRuntimeCommit
