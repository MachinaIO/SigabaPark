import Definitions.Def_Foundations_ThresholdGapSingleHost

/-! Split a word-level game at the selected raw call. All public calls before
the pivot choose right and all later calls choose left, with the exact AD and
server ledgers carried between phases. A pivot can be an invalid word or a
setup call; the adversary can also halt before it reaches the pivot. -/
namespace Foundations.ThresholdGapRawPause
open SigabaNeo Cslib ThresholdGapGames ThresholdGapPivot
abbrev Run (α : Type) := ProbOracleComp (fun _ : Query => Word) α
abbrev Saved (α : Type) := Sum α (Query × (Word → Run α))

def pause {α : Type} : (A : Run α) → ℕ → Run (Saved α)
  | .pure x,_ => pure (.inl x)
  | .liftBind (.inl n) k,j => ProbOracleComp.sample (ProbComp.unifFin n) >>= fun r => pause (k r) j
  | .liftBind (.inr z) k,0 => pure (.inr (z,k))
  | .liftBind (.inr z) k,j+1 => ProbOracleComp.query z >>= fun r => pause (k r) j

variable (p : ThresholdDec.Params) (I : Impl ThresholdDec.sig)
noncomputable def resume {α : Type} (bit : Bool) : Saved α × State → PMF (α × State)
  | (.inl x,s) => PMF.pure (x,s)
  | (.inr (z,k),s) => (decOracle p I bit z s).bind fun a => ProbOracleComp.runWith (decOracle p I false) (k a.1) a.2

noncomputable def splitRun {α : Type} (bit : Bool) (A : Run α) (j : ℕ) (s : State) :=
  (ProbOracleComp.runWith (decOracle p I true) (pause A j) s).bind (resume p I bit)

private theorem adScope (b : Bool) : scopedOracle (fun _ d => d) p I b=decOracle p I b := rfl

theorem past {α : Type} (A : Run α) (j n : ℕ) (late : j<n) (b : Bool) (s : State) :
    (ProbOracleComp.runWith (counted (fun _ d => d) p I (fun l => decide (l<j+b.toNat))) A (n,s)).map
      (fun z => (z.1,z.2.2))=ProbOracleComp.runWith (decOracle p I false) A s := by
  induction A using ProbOracleComp.induction generalizing n s with
  | pure x => simp [ProbOracleComp.runWith_pure]
  | sample_bind k f ih => simp [ProbOracleComp.runWith_sample_bind,PMF.map_bind,ih _ _ late,Function.comp_def]
  | query_bind z f ih =>
    have flag : decide (n<j+b.toNat)=false := by cases b <;> simp <;> omega
    simp only [ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query,counted,flag,adScope,PMF.map_bind,PMF.bind_map]
    apply congrArg (PMF.bind _)
    funext a
    exact ih a.1 (n+1) (by omega) a.2

theorem splice {α : Type} (A : Run α) (j n : ℕ) (b : Bool) (s : State) :
    (ProbOracleComp.runWith (counted (fun _ d => d) p I (fun l => decide (l<n+j+b.toNat))) A (n,s)).map
      (fun z => (z.1,z.2.2))=splitRun p I b A j s := by
  induction A using ProbOracleComp.induction generalizing n j s with
  | pure x =>
    rw [splitRun,show pause (pure x : Run α) j=pure (.inl x) from pause.eq_1 ..]
    simp [ProbOracleComp.runWith_pure,resume]
  | sample_bind k f ih =>
    change _=(ProbOracleComp.runWith _ (ProbOracleComp.sample (ProbComp.unifFin k) >>= _) s).bind _
    simp only [ProbOracleComp.runWith_sample_bind,PMF.map_bind,PMF.bind_bind]
    apply congrArg (PMF.bind _);funext a;exact ih a j n s
  | query_bind z f ih =>
    cases j with
    | zero =>
      have fl : decide (n+(0:ℕ)<n+0+b.toNat)=b := by cases b <;> simp
      change _=(ProbOracleComp.runWith _ (pure (Sum.inr (z,f) : Saved α)) s).bind _
      simp only [ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query,ProbOracleComp.runWith_pure,PMF.pure_bind,
        counted,Nat.add_zero,show decide (n<n+b.toNat)=b by simpa using fl,adScope,PMF.map_bind,PMF.bind_map,resume]
      apply congrArg (PMF.bind _);funext a
      exact past p I (f a.1) n (n+1) (by omega) b a.2
    | succ j =>
      have fl : decide (n<n+(j+1)+b.toNat)=true := by simp;omega
      change _=(ProbOracleComp.runWith _ (ProbOracleComp.query z >>= _) s).bind _
      simp only [ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query,counted,fl,adScope,PMF.map_bind,PMF.bind_map,PMF.bind_bind]
      apply congrArg (PMF.bind _);funext a
      simp only [Function.comp_apply]
      rw [show ((pure a.1 : Run Word)).bind f=f a.1 from rfl]
      simpa only [splitRun,show n+(j+1)=n+1+j by omega] using ih a.1 j (n+1) a.2

theorem reduction (A : Machine 3) :
    |outputsOne (A.runWith (decOracle p I false) (ThresholdDec.paramsWord p) {})-
      outputsOne (A.runWith (decOracle p I true) (ThresholdDec.paramsWord p) {})|≤
    ∑ j∈Finset.range A.time, |outputsOne (splitRun p I false (A.machine.runOracle A.time (ThresholdDec.paramsWord p)) j {})-
      outputsOne (splitRun p I true (A.machine.runOracle A.time (ThresholdDec.paramsWord p)) j {})| := by
  have val (j : ℕ) (b : Bool) : value p A (pivot (fun _ d => d) p I j b)=
      outputsOne (splitRun p I b (A.machine.runOracle A.time (ThresholdDec.paramsWord p)) j {}) := by
    rw [adjacent]
    have h := splice p I (A.machine.runOracle A.time (ThresholdDec.paramsWord p)) j 0 b {}
    simp only [Nat.zero_add] at h
    rw [←h]
    unfold value outputsOne prob
    rw [PMF.toOuterMeasure_map_apply]
    rfl
  simpa only [val,adScope] using loss (fun _ d => d) p I A

end Foundations.ThresholdGapRawPause
