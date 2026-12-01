import Definitions.Def_Foundations_ThresholdGapRawChallenge

open Foundations
open Foundations.ThresholdGapRawChallenge
open SigabaNeo Cslib ThresholdGapRawPause ThresholdGapRawDispatch ThresholdGapRawLedger ThresholdGapRawServer ThresholdGapRawDrive ThresholdGapGames
open GenericThresholdSig (Key)
open GenericThresholdDec (words sp)
open ThresholdGapChosen (Choice)
variable (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig) (E : Impl PKE.sig)
open Foundations.ThresholdGapRawChallenge

theorem solution (ks : List Key) (hl : ks.length=p.n) (hk : ∀ v∈ks,v∈(PKE.keyGen b E).support)
    (L : Finset (Fin p.n)) (s : State) (hL : L.map (index p.n)=s.corrupt)
    (m n d : Word) (hm : ThresholdDec.IsMsg p m) (hn : ThresholdDec.IsMsg p n) (hd : ThresholdDec.IsAD p d)
    (k : Word → Run Bool) (bit : Bool) :
    answer p b S E ks L (choice p b S E (GenericThresholdDec.pack ks).1 s m n d hm hn hd k) bit =
      (ThresholdDec.enc p (GenericThresholdDecC.implementation p b S E) (GenericThresholdDec.pack ks).1 (if bit then n else m) d).bind fun ct =>
        (ProbOracleComp.runWith (decOracle p (GenericThresholdDecC.implementation p b S E) false) (k ct)
          (install (mark s d) (GenericThresholdDec.pack ks))).map Prod.fst := by
  apply Foundations.ThresholdGapRawChallenge.pivot (ks:=ks) (hl:=hl) (hk:=hk) (L:=L) (s:=s) (hL:=hL) (m:=m) (n:=n) (d:=d) (hm:=hm) (hn:=hn) (hd:=hd) (k:=k) (bit:=bit) <;> assumption
