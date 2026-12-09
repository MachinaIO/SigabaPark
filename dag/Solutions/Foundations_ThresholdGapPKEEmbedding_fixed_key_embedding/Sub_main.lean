import Definitions.Def_Foundations_ThresholdGapPKEEmbedding

open Foundations
open Foundations.ThresholdGapPKEEmbedding
open SigabaNeo Cslib Threshold ThresholdGapRoster ThresholdGapPKEPort ThresholdGapPKEChallenge
open GenericThresholdDec (words sp)
open GenericThresholdDecC GenericThresholdDecC.Adaptive
variable (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig) (E : Impl PKE.sig)
open Foundations.ThresholdGapPKEEmbedding

theorem solution (k : ℕ) (j : Fin p.n) (J L : Finset (Fin p.n)) (hj : j∉J) (pk m d : Word)
    (sk others : Fin p.n → Word) (keys : ∀ i,i≠j → others i=sk i) (A : Word → Program p.n Word Word Word Bool)
    (bit : Bool) (hc : PKE.Correct b E) (hk : (share p.n pk (j+1),sk j)∈(PKE.keyGen b E).support)
    (hm : ThresholdDec.IsMsg p m) (hd : ThresholdDec.IsAD p d)
    (width : FixedWidth words (sp p) S (ThresholdDec.IsMsg p) k) (legal : Domain p b S) :
    (ProbOracleComp.runWith (PKE.ccaOracle b E false bit (share p.n pk (j+1)) (sk j))
      (attack p b S E k j J L pk m d others A) []).map Prod.fst =
    hybrid p b S E k (if bit then j.val+1 else j.val) J L pk m d sk A := by
  apply Foundations.ThresholdGapPKEEmbedding.adjacent (k:=k) (j:=j) (J:=J) (L:=L) (hj:=hj) (pk:=pk) (m:=m) (d:=d) (sk:=sk) (others:=others) (keys:=keys) (A:=A) (bit:=bit) (hc:=hc) (hk:=hk) (hm:=hm) (hd:=hd) (width:=width) (legal:=legal) <;> assumption
