import Definitions.Def_Foundations_ThresholdVESSBoardProof

open Foundations
open Foundations.ThresholdVESSBoardProof
open SigabaNeo Cslib ThresholdElGamalFull ThresholdVESSBoardTape ThresholdVESSBitPlan PrimeShamirTapeSchemes
variable {q N k P : ℕ} [Fact q.Prime] [NeZero P]
variable (H : Subgroup (ZMod P)ˣ)
variable [Module (ZMod q) (Additive H)]
open Foundations.ThresholdVESSBoardProof

theorem solution (w b : ℕ) (hw : P<2^w) (hn : 1<P) (hb : 2*q≤2^b) (g : H) (pk : Fin N → H)
    (x : Fin N → ZMod q) (a : Fin k → ZMod q) (r : Fin (N*b) → ZMod q) :
    (tape x k P w b).run (encodeTuple [ThresholdRSAUnitTape.word w g.val,pack b a,
      flat (fun i => ThresholdRSAUnitTape.word w (pk i).val),pack b r]) =
      PMF.pure (encode H w b (plan (Additive.ofMul g) (fun i => Additive.ofMul (pk i)) x a (coin r))) := by
  apply Foundations.ThresholdVESSBoardProof.compiled (w:=w) (b:=b) (hw:=hw) (hn:=hn) (hb:=hb) (g:=g) (pk:=pk) (x:=x) (a:=a) (r:=r) <;> assumption
