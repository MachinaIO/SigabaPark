import Definitions.Def_Foundations_OAEPOriginalCompletion
/-! Complete the sparse checksum cache while preserving which entries
have actually been read. Failed fresh validations leave this cache alone. -/
namespace Foundations.OAEPTrackedChecks
open Cslib SigabaNeo ROM FOFalsePositive OAEPCheckCommands OAEPChecksumClient OAEPPlusROM
open scoped ENNReal

abbrev K (w : Widths) := FOFalsePositive.Cache (X w) (R w)
abbrev T (w : Widths) := X w → R w
noncomputable def fill (w : Widths) (k : K w) :=
  (RandomOracle.complete (fun _ : X w => coins w) k).map (k,·)
noncomputable def exposed (w : Widths) : (q : X w ⊕ Claim w) → StateT (K w × T w) PMF (Resp (R w) q)
  | .inl x => fun (k,t) => PMF.pure (t x,Function.update k x (some (t x)),t)
  | .inr c => fun (k,t) => PMF.pure (check (commit w) (fun c : Claim w => c.map Prod.fst) none k c,k,t)
noncomputable abbrev sparse (w : Widths) := FOFalsePositive.lazy (coins w) (commit w) (fun c : Claim w => c.map Prod.fst) none

theorem atomic (w : Widths) (q : X w ⊕ Claim w) (k : K w) :
    ((sparse w q k).bind fun z => (fill w z.2).map (z.1,·))=(fill w k).bind (exposed w q) := by
  cases q with
  | inr c => simp [sparse,FOFalsePositive.lazy,fill,exposed,PMF.map_comp,PMF.bind_map,PMF.map,Function.comp_def]
  | inl x =>
    have h := congrArg (PMF.map (fun z : R w × T w => (z.1,Function.update k x (some z.1),z.2)))
      (RandomOracle.answer_complete (fun _ : X w => coins w) k x)
    simp only [Probability.PMF.monad_bind_eq_bind,PMF.map_bind,PMF.map_comp,Function.comp_def] at h
    simp only [sparse,FOFalsePositive.lazy,fill,PMF.map_comp,PMF.bind_map,exposed,Function.comp_def,PMF.bind_pure_comp]
    apply Eq.trans _ h
    apply Probability.PMF.bind_congr_on_support;intro z hz
    have upd : z.2=Function.update k x (some z.1) := by
      cases h : k x with
      | none =>
        simp only [RandomOracle.answer,h] at hz
        obtain ⟨r,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz;rfl
      | some r =>
        simp only [RandomOracle.answer,h,PMF.support_pure,Set.mem_singleton_iff] at hz
        have eq : z=(r,k) := (PMF.mem_support_pure_iff (r,k) z).mp hz
        subst z;funext m;by_cases same : m=x <;> simp_all [Function.update_apply]
    apply Probability.PMF.map_congr_on_support;intro t _;rw [←upd] <;> rfl

noncomputable def journal {S : Type} (w : Widths) (z : S × K w) := (fill w z.2).map (z.1,·)

theorem port {I S : Type} (w : Widths) (svc : I → S → PMF (Action (X w) (R w) (Claim w) S))
    (q : I) (st : S × K w) :
    ((handler svc (sparse w) q st).bind fun z => (journal w z.2).map (z.1,·))=
      (journal w st).bind (handler svc (exposed w) q) := by
  simp only [handler,journal,PMF.bind_bind,PMF.bind_map,PMF.map_comp,Function.comp_def]
  rw [PMF.bind_comm (fill w st.2) (svc q st.1)]
  apply Probability.PMF.bind_congr_on_support;intro a _
  cases a with
  | inl z => simp [eval,PMF.map,Function.comp_def]
  | inr v =>
    obtain ⟨q,f⟩ := v
    have h := congrArg (PMF.map (attach f)) (atomic w q st.2)
    simpa only [eval,PMF.bind_map,PMF.map_bind,PMF.map_comp,Function.comp_def,attach] using h

theorem adaptive {ops : ℕ} {S : Type} (w : Widths)
    (svc : Fin ops × Word → S → PMF (Action (X w) (R w) (Claim w) S))
    (A : Machine ops) (arg : Word) (s : S × K w) :
    ((A.runWith (handler svc (sparse w)) arg s).bind fun z => (journal w z.2).map (z.1,·))=
      (journal w s).bind (fun st => A.runWith (handler svc (exposed w)) arg st) :=
  ProbOracleComp.runWith_simulation _ _ (journal w) (port w svc) _ s
end Foundations.OAEPTrackedChecks
