import Definitions.Def_Foundations_ThresholdVESSDealerExtract

open Foundations Foundations.ThresholdVESSDealerExtract
open SigabaNeo Cslib ROM ThresholdVESSBitPlan ThresholdVESSDealerSound Polynomial
open scoped ENNReal
variable {q P N k d : ℕ} [Fact q.Prime] [NeZero P] (H : Subgroup (ZMod P)ˣ)
  [Module (ZMod q) (Additive H)] [Fintype (Additive H)]
variable (g : Additive H) (pk : Fin N → Additive H) (x : Fin N → ZMod q)
variable (idx : Fin k → Fin N) (sk : Fin k → ZMod q)

/-- Interpolation from distinct recipient points explains all coefficient commitments and decryptions of accepted boards except with the stated random-oracle probability. -/
theorem Foundations.ThresholdVESSDealerExtract.adaptive_dealer_extraction (w b n : ℕ) (h : ROM.Params) (hw : P≤2^w) (hg : g≠0) (bits : 2^h.outLen≤q)
    (A : Dealer (N:=N) (k:=k) (d:=d) H) (Q : ℕ) (hq : A.IsQueryBounded Q)
    (idxDistinct : Function.Injective (x ∘ idx)) (keys : ∀ j,pk (idx j)=sk j • g)
    (gen : Function.Bijective (fun a : ZMod q => a • g)) :
    (experiment H g pk x w b h A).toOuterMeasure {z |
      let v := z.1
      let B := v.1.1
      let fs := decodeTuple 2 v.1.2
      let salt := fs.getD 0 []
      let raw := fs.getD 1 []
      let c := ThresholdVESSSaltedROM.challenge q v.2
      ¬explains H g pk x B (extract H g x idx sk B) ∧ salt.length=n ∧
        (ThresholdVESSPublicVerify.address H g pk x B w b v.1.2).length≤h.maxInput ∧
        v.1.2=ThresholdVESSProgrammedProof.reply salt raw ∧ raw=ThresholdVESSSimLaw.output H g pk x B w b c
          (ThresholdVESSSimLaw.transcript H g pk x B c (ThresholdVESSSaltedChecker.coins b raw))} ≤
        (Q+1:ℕ)*(1/2^h.outLen) := by
  sorry
