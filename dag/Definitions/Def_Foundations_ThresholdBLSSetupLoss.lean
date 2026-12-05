import Definitions.Def_Foundations_ThresholdBLSSetupTape

/-! Event-level domination for any continuation of the compiled span setup. -/
namespace Foundations.ThresholdBLSSetupLoss
open SigabaNeo Cslib Pairing ThresholdBLSLinear ThresholdBLSEmbedding
open PrimeShamirTapeSchemes (pack)
open Probability.PMF
variable (P : Certified.Params) {N d : ℕ}

theorem bound {Y : Type} (mat : Fin N → ThresholdSpanSharing.Form (F P) (Fin d → F P))
    (u : Fin d → F P) (a : F P) (t : ℕ) (next : W → PMF Y) (ok : Y → Prop) :
    ThresholdBLSCoins.survival t ^ d * prob ((uniformOfFintype (Fin d → F P)).bind
      (fun r => next (encodeTuple [encodeTuple (List.ofFn fun i => P.val.g2 (mat i (a,r+a • u)).val),
        pack (ThresholdBLSSetupMatrix.wordWidth P) (offset P mat r),P.val.g2 a.val]))) ok ≤
    prob (((ThresholdBLSSetupTape.machine P (ThresholdBLSSetupTape.entry P mat) (slope P mat u) t).run
      (encodeTuple [P.val.g2 a.val])).bind next) ok := by
  rw [ThresholdBLSSetupTape.setup,PMF.bind_map]
  simpa [Function.comp_def] using ThresholdBLSCoins.event P t (fun r : Fin d → F P => next
    (encodeTuple [encodeTuple (List.ofFn fun i => P.val.g2 (mat i (a,r+a • u)).val),
      pack (ThresholdBLSSetupMatrix.wordWidth P) (offset P mat r),P.val.g2 a.val])) ok

end Foundations.ThresholdBLSSetupLoss
