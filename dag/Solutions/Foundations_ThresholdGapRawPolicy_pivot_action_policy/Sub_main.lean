import Definitions.Def_Foundations_ThresholdGapRawPolicy

open Foundations
open Foundations.ThresholdGapRawPolicy
open SigabaNeo Cslib ThresholdGapRawPause ThresholdGapRawDispatch ThresholdGapRawLedger ThresholdGapRawDrive
open ThresholdGapRawChallenge ThresholdGapRawServer ThresholdGapGames ThresholdGapPivot
open GenericThresholdSig (Key)
open ThresholdGapChosen (Choice)
variable (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig) (E : Impl PKE.sig)
open Foundations.ThresholdGapRawPolicy

theorem solution (ks : List Key) (hl : ks.length=p.n) (hk : ∀ v∈ks,v∈(PKE.keyGen b E).support)
    (L : Finset (Fin p.n)) (s : State) (hL : L.map (index p.n)=s.corrupt)
    (D : DefaultPair p) (a : Action p.n) (h : lawful p a) (k : Word → Run Bool) (bit : Bool) :
    play p b S E ks L bit (select p b S E D (GenericThresholdDec.pack ks).1 s a k)=
      (ProbOracleComp.runWith (plain p b E ks) (serve p b S E (GenericThresholdDec.pack ks).1 bit a) ()).bind fun v =>
      (ProbOracleComp.runWith (decOracle p (GenericThresholdDecC.implementation p b S E) false) (k v.1)
        (install (advance p s a) (GenericThresholdDec.pack ks))).map Prod.fst := by
  apply Foundations.ThresholdGapRawPolicy.select_law (ks:=ks) (hl:=hl) (hk:=hk) (L:=L) (s:=s) (hL:=hL) (D:=D) (a:=a) (h:=h) (k:=k) (bit:=bit) <;> assumption
