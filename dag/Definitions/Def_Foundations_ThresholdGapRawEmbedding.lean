import Definitions.Def_Foundations_ThresholdGapRawPolicy

/-! Exact coupling of the compiled two-stage policy to a suspended raw
program with keys installed. Messages, associated data and subsequent raw
words may all depend on the preceding adaptive interaction. -/
set_option backward.isDefEq.respectTransparency false
namespace Foundations.ThresholdGapRawEmbedding
open SigabaNeo Cslib ThresholdGapRawPause ThresholdGapRawDispatch ThresholdGapRawLedger ThresholdGapRawDrive
open ThresholdGapRawChallenge ThresholdGapRawServer ThresholdGapRawPolicy ThresholdGapGames ThresholdGapPivot
open GenericThresholdSig (Key)
variable (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig) (E : Impl PKE.sig)

theorem corrupt (s : State) (a : Action p.n) : (advance p s a).corrupt=s.corrupt := by
  rcases a with _|⟨m,n,d⟩|⟨i,c,d⟩ <;> try rfl
  change (next s _ _).corrupt=s.corrupt
  unfold next;split <;> rfl

theorem step (ks : List Key) (hl : ks.length=p.n) (hk : ∀ v∈ks,v∈(PKE.keyGen b E).support)
    (bit : Bool) (z : Query) (s : State) :
    decOracle p (GenericThresholdDecC.implementation p b S E) bit z (install s (GenericThresholdDec.pack ks))=
      (ProbOracleComp.runWith (plain p b E ks) (serve p b S E (GenericThresholdDec.pack ks).1 bit (decode p z s)) ()).map
        (fun w => (w.1,install (advance p s (decode p z s)) (GenericThresholdDec.pack ks))) := by
  rw [←registered p b S E ks hl hk bit z s,op,PMF.map_comp]
  rfl

theorem simulation (ks : List Key) (hl : ks.length=p.n) (hk : ∀ v∈ks,v∈(PKE.keyGen b E).support)
    (L : Finset (Fin p.n)) (D : DefaultPair p) (bit : Bool) (A : Run Bool) (j : ℕ)
    (s : State) (hL : L.map (index p.n)=s.corrupt) :
    play p b S E ks L bit (policy p b S E D (GenericThresholdDec.pack ks).1 A j s) =
    (splitRun p (GenericThresholdDecC.implementation p b S E) bit A j (install s (GenericThresholdDec.pack ks))).map Prod.fst := by
  induction A using ProbOracleComp.induction generalizing s j with
  | pure v =>
    rw [show policy p b S E D _ (pure v : Run Bool) j s=pure (dummy p D v) from policy.eq_1 ..,pure_play,dummy_answer]
    rw [splitRun,show pause (pure v : Run Bool) j=pure (.inl v) from pause.eq_1 ..]
    simp [resume]
  | sample_bind n f ih =>
    change play p b S E ks L bit (ProbOracleComp.sample (ProbComp.unifFin n) >>= _) =
      ((ProbOracleComp.runWith _ (ProbOracleComp.sample (ProbComp.unifFin n) >>= _) _).bind _).map _
    rw [play_bind]
    simp only [ProbOracleComp.runWith_sample,ProbOracleComp.runWith_sample_bind,PMF.bind_map,PMF.bind_bind,PMF.map_bind,Function.comp_def]
    apply congrArg (PMF.bind _);funext r
    have h := ih r j s hL
    rw [splitRun,PMF.map_bind] at h
    convert h using 1 <;> rfl
  | query_bind z f ih =>
    cases j with
    | zero =>
      change play p b S E ks L bit (select p b S E D _ s _ _) =
        ((ProbOracleComp.runWith _ (pure (Sum.inr (z,f) : Saved Bool)) _).bind _).map _
      rw [ProbOracleComp.runWith_pure,PMF.pure_bind,resume,step p b S E ks hl hk,PMF.bind_map,PMF.map_bind]
      exact select_law p b S E ks hl hk L s hL D _ (law_decode p z s) f bit
    | succ j =>
      change play p b S E ks L bit (serve p b S E _ true _ >>= _) =
        ((ProbOracleComp.runWith _ (ProbOracleComp.query z >>= _) _).bind _).map _
      rw [play_bind,ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query,step p b S E ks hl hk]
      simp only [PMF.bind_map,PMF.bind_bind,PMF.map_bind,Function.comp_apply]
      apply congrArg (PMF.bind _);funext w
      rw [show ((pure w.1 : Run Word)).bind f=f w.1 from rfl]
      simpa only [splitRun,PMF.map_bind] using ih w.1 j (advance p s (decode p z s)) (hL.trans (corrupt p s _).symm)

end Foundations.ThresholdGapRawEmbedding
