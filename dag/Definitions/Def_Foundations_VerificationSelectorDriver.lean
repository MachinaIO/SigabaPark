import Definitions.Def_Foundations_VerificationCaptureGame
import Definitions.Def_Foundations_ThresholdOracleDriver

/-! A clocked selector driver that exports the captured verification request even at timeout. -/
namespace Foundations.VerificationSelectorDriver
open SigabaNeo Cslib VerificationReplay VerificationCapture VerificationCaptureGame
open VerificationSelector (selectQuery)

theorem selected_length (p : MAC.Params) (I : Impl MAC.sig) (k : W) (T : ℕ) (a : Pgm)
    (bounded : a.QueriesSatisfy fun q => q.2.length≤T) (i : ℕ) (s : Signed) :
    ∀ z ∈ (ProbOracleComp.runWith (MAC.signOracle p I k) (selectQuery p a s i) s).support,z.1.length≤T := by
  induction a generalizing s i with
  | pure y => simp [selectQuery,ProbOracleComp.runWith_pure]
  | liftBind op c ih =>
    obtain ⟨hq,hc⟩ := OracleComp.QueriesSatisfy.liftBind_iff.mp bounded
    cases op with
    | inl n =>
      simp only [selectQuery]
      intro z hz
      change z ∈ (ProbOracleComp.runWith _ (ProbOracleComp.sample (ProbComp.unifFin n) >>= fun j => selectQuery p (c j) s i) s).support at hz
      rw [ProbOracleComp.runWith_sample_bind] at hz
      obtain ⟨j,_,hj⟩ := (PMF.mem_support_bind_iff ..).mp hz
      exact ih j (hc j) i s z hj
    | inr q =>
      cases i with
      | zero =>
        simp only [selectQuery,ProbOracleComp.runWith_pure,PMF.mem_support_pure_iff]
        intro z hz
        change z ∈ (PMF.pure (if q.1=MAC.signOp then [] else q.2,s)).support at hz
        rw [PMF.mem_support_pure_iff] at hz
        subst z
        split <;> first | exact hq | simp
      | succ i =>
        simp only [selectQuery]
        split
        · split
          · change ∀ z ∈ ((MAC.signOracle p I k (0,q.2) s).bind _).support, _
            intro z hz
            obtain ⟨j,hj,hz⟩ := (PMF.mem_support_bind_iff ..).mp hz
            have msg : MAC.IsMsg p q.2 := by assumption
            obtain ⟨t,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp (by simpa [MAC.signOracle,msg] using hj)
            exact ih t (hc t) i _ z hz
          · exact ih [] (hc []) i s
        · exact ih _ (hc _) i s

noncomputable def finish (T : ℕ) (_ : W) (s : St) := PMF.pure ((result ([],s)).1.take T,s)
noncomputable def machine (p : MAC.Params) (A : Machine 2) :=
  ThresholdOracleDriver.driver A (MAC.paramsWord p) 0 A.time
noncomputable def ports (p : MAC.Params) (I : Impl MAC.sig) (k : W) (i T : ℕ) :=
  ThresholdOracleDriver.oracle (fun _ (_ : St) => PMF.pure (wire (.live i),([] : Signed)))
    (oracle p I k) (finish T)

theorem law (p : MAC.Params) (I : Impl MAC.sig) (k : W) (i : ℕ) (A : Machine 2) :
    ((machine p A).runWith (ports p I k i A.time) [] ([],[])).map (fun z => (z.1,z.2.2)) =
      ProbOracleComp.runWith (MAC.signOracle p I k)
        (selectQuery p (A.machine.runOracle A.time (MAC.paramsWord p)) [] i) [] := by
  rw [machine,ports,ThresholdOracleDriver.law _ _ _ _ _ _ _ (by
    intro w s z hz;rw [finish,PMF.mem_support_pure_iff] at hz;subst z;exact List.length_take_le ..) _ (by simp)]
  let a := A.machine.runOracle A.time (MAC.paramsWord p)
  let h := selector p I k a i []
  have he (z : W × St) : result ([],z.2)=result z := rfl
  simp only [PMF.pure_bind,finish,PMF.bind_pure_comp,PMF.map_comp,Function.comp_def]
  rw [PMF.map_bind]
  simp only [PMF.pure_map]
  change ((A.runWith (oracle p I k) _ _).map (fun z => ((result z).1.take A.time,z.2.2)))=_
  have mapped := congrArg (PMF.map (fun (z : W × Signed) => (z.1.take A.time,z.2))) h
  unfold VerificationCaptureGame.run at mapped
  rw [PMF.map_comp] at mapped
  refine mapped.trans ?_
  conv_rhs => rw [←PMF.map_id (ProbOracleComp.runWith _ _ [])]
  simp only [PMF.map]
  apply Probability.PMF.bind_congr_on_support
  intro z hz
  apply congrArg PMF.pure
  exact Prod.ext (List.take_of_length_le (selected_length p I k A.time a
    (Turing.MultiTapePTM.query_bounds_runOracle ..).2 i [] z hz)) rfl

theorem cost (p : MAC.Params) (A : Machine 2) :
    (machine p A).cost ≤ 4*(A.time+(MAC.paramsWord p).length+A.cost+39)^7 := by
  simpa [machine] using ThresholdOracleDriver.cost_uniform A (MAC.paramsWord p) 0 A.time
end Foundations.VerificationSelectorDriver
