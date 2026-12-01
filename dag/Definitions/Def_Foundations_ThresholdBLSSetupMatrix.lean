import Definitions.Def_Foundations_ThresholdBLSMaskWords
import Definitions.Def_Foundations_ThresholdBLSVectors

/-! The compiled mask sampler followed by the public span matrix on runtime field elements. -/
namespace Foundations.ThresholdBLSSetupMatrix
open SigabaNeo SigabaNeo.Lattices.Algo Cslib Pairing ThresholdBLSLinear ThresholdBLSEmbedding
open RSAHashWires RSAHashStages ShamirRoot
open PrimeShamirTapeSchemes (pack)
variable (P : Certified.Params) {N d : ℕ}
abbrev Matrix := Fin N → Fin d → F P
def wordWidth := P.val.q.log2+2
theorem padded (x : F P) : toBits (ThresholdBLSMaskTape.width P) x.val ++ [false]=toBits (wordWidth P) x.val := by
  apply RSATDF.InvModP.word_eq
  · simp [ThresholdBLSMaskTape.width,wordWidth]
  · rw [DHM.val_append_false]
    exact ModArith.toBits_lt_val ((ZMod.val_lt x).trans Nat.lt_log2_self)

def wide (i : Fin d) := Expr.cat (ThresholdBLSMaskWords.extract P i) (.literal [false])
noncomputable def resize (d : ℕ) := route (ThresholdBLSMaskWords.sizes P d)
  (ThresholdBLSMaskWords.concat (List.ofFn (fun i : Fin d => wide P i)))

theorem resize_run (x : Fin d → F P) : (resize P d).M.run (ThresholdBLSMaskTape.packet P x)=
    PMF.pure (pack (wordWidth P) x) := by
  change (resize P d).M.run (encodeTuple (ThresholdBLSMaskWords.words P x))=_
  rw [resize,route_run _ _ _ (ThresholdBLSMaskWords.lens P x),ThresholdBLSMaskWords.eval_concat,List.map_ofFn]
  simp [wide,eval,ThresholdBLSMaskWords.read,padded,Function.comp_def,PrimeShamirTapeSchemes.pack]

noncomputable def machine (m : Matrix P (N:=N) (d:=d)) (t : ℕ) :=
  ThresholdBLSMaskTape.machine P t d ((resize P d).M.andThenLin (ThresholdGSFlatVector.dots (wordWidth P) m).M)

theorem sample (m : Matrix P (N:=N) (d:=d)) (t : ℕ) (input : ThresholdBLSLinear.W) :
    (machine P m t).run input=(ThresholdBLSCoins.vector P t).map (fun x : Fin d → F P =>
      pack (wordWidth P) (fun i => ∑ j,m i j*x j)) := by
  have cap : 2*P.val.q ≤ 2^(wordWidth P) := by
    unfold wordWidth
    rw [show P.val.q.log2+2=(P.val.q.log2+1)+1 by omega,pow_succ]
    have h := Nat.lt_log2_self (n:=P.val.q)
    omega
  rw [machine,ThresholdBLSMaskTape.run]
  simp only [Machine.run_andThenLin,resize_run,PMF.pure_bind,ThresholdGSFlatVector.dot_run _ cap]
  exact PMF.bind_pure_comp ..

end Foundations.ThresholdBLSSetupMatrix
