import Definitions.Def_Foundations_ThresholdGapRawLedger

/-! Compile all registered raw words before or after a challenge into the
typed ordinary component interface. The state carried in the public program
contains the coalition and AD budgets; the server secrets stay in the host. -/
namespace Foundations.ThresholdGapRawDrive
open SigabaNeo Cslib ThresholdGapRawPause ThresholdGapRawDispatch ThresholdGapRawLedger ThresholdGapRawServer ThresholdGapGames
open GenericThresholdSig (Key)
variable (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig) (E : Impl PKE.sig)

noncomputable def drive {α : Type} (pk : Word) (bit : Bool) : Run α → State → ThresholdGapRoster.Program p.n Word Word Word α
  | .pure x,_ => pure x
  | .liftBind (.inl n) k,s => ProbOracleComp.sample (ProbComp.unifFin n) >>= fun r => drive pk bit (k r) s
  | .liftBind (.inr z) k,s =>
    let a := decode p z s
    serve p b S E pk bit a >>= fun w => drive pk bit (k w) (advance p s a)

theorem unlimited {α : Type} (ks : List Key) (bit : Bool) (A : Run α) (s : State) :
    (ProbOracleComp.runWith (plain p b E ks) (drive p b S E (GenericThresholdDec.pack ks).1 bit A s) ()).map Prod.fst =
      (ProbOracleComp.runWith (op p b S E ks bit) A s).map Prod.fst := by
  induction A using ProbOracleComp.induction generalizing s with
  | pure x => rw [show drive p b S E _ bit (pure x : Run α) s=pure x from drive.eq_1 ..];simp
  | sample_bind n f ih =>
    change (ProbOracleComp.runWith _ (ProbOracleComp.sample (ProbComp.unifFin n) >>= _) ()).map _=_
    simp only [ProbOracleComp.runWith_sample_bind,PMF.map_bind]
    apply congrArg (PMF.bind _);funext r;exact ih r s
  | query_bind z f ih =>
    change (ProbOracleComp.runWith _ (serve p b S E _ bit _ >>= _) ()).map _=_
    simp only [ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query,PMF.map_bind,op,PMF.bind_map,Function.comp_def]
    apply congrArg (PMF.bind _);funext a;rcases a with ⟨w,⟨⟩⟩
    exact ih w _

theorem reserved {α : Type} (ks : List Key) (L U : Finset (Fin p.n)) (tag : Word) (bit : Bool)
    (A : Run α) (s : State) (rep : Represents p L U tag s) :
    (ProbOracleComp.runWith (ThresholdGapRoster.oracle p.t L tag [] (ThresholdGapPKEPort.actual b E (ThresholdGapPKEKeys.sec p ks)))
      (drive p b S E (GenericThresholdDec.pack ks).1 bit A s) U).map Prod.fst =
      (ProbOracleComp.runWith (op p b S E ks bit) A s).map Prod.fst := by
  induction A using ProbOracleComp.induction generalizing s U with
  | pure x => rw [show drive p b S E _ bit (pure x : Run α) s=pure x from drive.eq_1 ..];simp
  | sample_bind n f ih =>
    change (ProbOracleComp.runWith _ (ProbOracleComp.sample (ProbComp.unifFin n) >>= _) U).map _=_
    simp only [ProbOracleComp.runWith_sample_bind,PMF.map_bind]
    apply congrArg (PMF.bind _);funext r;exact ih r _ _ rep
  | query_bind z f ih =>
    change (ProbOracleComp.runWith _ (serve p b S E _ bit _ >>= _) U).map _=_
    rw [ProbOracleComp.runWith_bind,port p b S E ks L U tag _ s bit _ rep (parsed p z s)]
    simp only [ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query,PMF.map_bind,op,PMF.bind_map,Function.comp_def]
    apply congrArg (PMF.bind _);funext a;rcases a with ⟨w,⟨⟩⟩
    exact ih w _ _ (preserved p b E L U tag s _ rep (parsed p z s))

theorem rawRun {α : Type} (ks : List Key) (hn : ks.length=p.n) (hk : ∀ v∈ks,v∈(PKE.keyGen b E).support)
    (bit : Bool) (A : Run α) (s : State) :
    (ProbOracleComp.runWith (op p b S E ks bit) A s).map Prod.fst =
      (ProbOracleComp.runWith (decOracle p (GenericThresholdDecC.implementation p b S E) bit) A (install s (GenericThresholdDec.pack ks))).map Prod.fst := by
  have h := ProbOracleComp.runWith_map_state (op p b S E ks bit) (decOracle p (GenericThresholdDecC.implementation p b S E) bit)
    (fun s => install s (GenericThresholdDec.pack ks)) (fun z s => registered p b S E ks hn hk bit z s) A s
  rw [←h,PMF.map_comp]
  rfl

end Foundations.ThresholdGapRawDrive
