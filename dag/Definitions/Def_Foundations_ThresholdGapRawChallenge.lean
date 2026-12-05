import Definitions.Def_Foundations_ThresholdGapRawDrive

/-! Encoding the hidden raw LR call as the single reserved-tag challenge.
The previous ledger may already contain the pivot AD, with servers charged
to earlier public encryptions on that AD. The stronger raw budget is checked
before the ordinary opening port is invoked. -/
namespace Foundations.ThresholdGapRawChallenge
open SigabaNeo Cslib ThresholdGapRawPause ThresholdGapRawDispatch ThresholdGapRawLedger ThresholdGapRawServer ThresholdGapRawDrive ThresholdGapGames
open GenericThresholdSig (Key)
open GenericThresholdDec (words sp)
open ThresholdGapChosen (Choice)
variable (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig) (E : Impl PKE.sig)

def mark (s : State) (d : Word) := {s with challenged:=insert d s.challenged}
noncomputable def choice (pk : Word) (s : State) (m n d : Word) (hm : ThresholdDec.IsMsg p m)
    (hn : ThresholdDec.IsMsg p n) (hd : ThresholdDec.IsAD p d) (k : Word → Run Bool) : Choice p where
  msg b := if b then n else m
  tag := d
  legalMsg b := by cases b <;> assumption
  legalAD := hd
  after ct := drive p b S E pk false (k ct) (mark s d)

noncomputable def answer (ks : List Key) (L : Finset (Fin p.n)) (a : Choice p) (bit : Bool) :=
  (SecretSharing.share (Z:=words) (sp p) S (a.msg bit)).bind fun w =>
    ((GenericThresholdDec.components p b E (GenericThresholdDec.pack ks).1 a.tag w).map encodeTuple).bind fun ct =>
      (ProbOracleComp.runWith (ThresholdGapRoster.oracle p.t L a.tag [] (ThresholdGapPKEPort.actual b E (ThresholdGapPKEKeys.sec p ks))) (a.after ct) L).map Prod.fst

theorem encryption (ks : List Key) (hl : ks.length=p.n) (hk : ∀ v∈ks,v∈(PKE.keyGen b E).support)
    (m d : Word) (hm : ThresholdDec.IsMsg p m) (hd : ThresholdDec.IsAD p d) :
    ThresholdDec.enc p (GenericThresholdDecC.implementation p b S E) (GenericThresholdDec.pack ks).1 m d =
      (SecretSharing.share (Z:=words) (sp p) S m).bind fun w => (GenericThresholdDec.components p b E (GenericThresholdDec.pack ks).1 d w).map encodeTuple := by
  rw [GenericThresholdDecC.implementation,GenericThresholdDecC.enc_eq,
    GenericThresholdDec.encryption_law p b S (GenericThresholdDecC.base b E) ks m d hl hk hm hd]
  rfl

theorem pivot (ks : List Key) (hl : ks.length=p.n) (hk : ∀ v∈ks,v∈(PKE.keyGen b E).support)
    (L : Finset (Fin p.n)) (s : State) (hL : L.map (index p.n)=s.corrupt)
    (m n d : Word) (hm : ThresholdDec.IsMsg p m) (hn : ThresholdDec.IsMsg p n) (hd : ThresholdDec.IsAD p d)
    (k : Word → Run Bool) (bit : Bool) :
    answer p b S E ks L (choice p b S E (GenericThresholdDec.pack ks).1 s m n d hm hn hd k) bit =
      (ThresholdDec.enc p (GenericThresholdDecC.implementation p b S E) (GenericThresholdDec.pack ks).1 (if bit then n else m) d).bind fun ct =>
        (ProbOracleComp.runWith (decOracle p (GenericThresholdDecC.implementation p b S E) false) (k ct)
          (install (mark s d) (GenericThresholdDec.pack ks))).map Prod.fst := by
  have valid : ThresholdDec.IsMsg p (if bit then n else m) := by cases bit <;> assumption
  rw [encryption p b S E ks hl hk _ d valid hd,PMF.bind_bind]
  unfold answer choice
  apply congrArg (PMF.bind _);funext w
  apply congrArg (PMF.bind _);funext ct
  have rep : Represents p L L d (mark s d) := ⟨hL,Finset.mem_insert_self _ _,hL ▸ Finset.subset_union_left⟩
  exact (reserved p b S E ks L L d false (k ct) (mark s d) rep).trans (rawRun p b S E ks hl hk false (k ct) (mark s d))

end Foundations.ThresholdGapRawChallenge
