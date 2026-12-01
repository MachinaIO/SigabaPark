import Definitions.Def_Foundations_ThresholdGapRawLedger

open Foundations
open Foundations.ThresholdGapRawLedger
open SigabaNeo Cslib Threshold ThresholdGapGames ThresholdGapPivot ThresholdGapRawServer ThresholdGapRawDispatch
open GenericThresholdDecC (base)
open GenericThresholdSig (Key)
variable (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig) (E : Impl PKE.sig)
open Foundations.ThresholdGapRawLedger

theorem Foundations.ThresholdGapRawLedger.shadow_preservation (L U : Finset (Fin p.n)) (tag : Word) (s : State) (a : Action p.n)
    (rep : Represents p L U tag s) (ok : permitted p s a) :
    Represents p L (debit p b E L U tag a) tag (advance p s a) := by
  sorry
