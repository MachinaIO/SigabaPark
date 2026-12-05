import Definitions.Def_Foundations_HashAuthCost
import Definitions.Def_Foundations_InlineRelay
import CslibFrontier.Probability.Product

/-! # One signing call from an arbitrary randomized oracle machine
Before the first valid query the attacker learns no key-dependent information.
After it, all further requests receive the empty word. Sample its continuation
independently for each possible bounded tag. Only the marginal at the actual
tag is used, so this preserves the joint output and signed-pair law exactly.
-/
namespace Foundations.HashAuthOneQuery
open SigabaNeo Cslib
abbrev W := List Bool
abbrev Seen := Option (W × W)
abbrev Q := Fin 1 × W
abbrev Program := ProbOracleComp (fun _ : Q => W) W
abbrev Plan (lens : Finset ℕ) := Option (HashPrediction.Msg lens) × (W → W)

noncomputable def oracle (lens : Finset ℕ) (reply : W → W) (q : Q) (s : Seen) : PMF (W × Seen) :=
  if s.isNone && decide (UHF.IsMsg lens q.2) then PMF.pure (reply q.2, some (q.2,reply q.2))
  else PMF.pure ([],s)

def evaluate {lens : Finset ℕ} (reply : W → W) (strategy : Plan lens) : W × Seen :=
  match strategy.1 with
  | none => (strategy.2 [], none)
  | some m => (strategy.2 (reply m.val), some (m.val,reply m.val))

noncomputable def closed (P : Program) : PMF W :=
  (ProbOracleComp.runWith (fun (_ : Q) (_ : Unit) => PMF.pure ([],())) P ()).map Prod.fst

theorem used (lens : Finset ℕ) (r : W → W) (P : Program) (pair : W × W) :
    ProbOracleComp.runWith (oracle lens r) P (some pair) =
      (closed P).map (fun w => (w,some pair)) := by
  induction P using ProbOracleComp.induction with
  | pure a => simp [closed]
  | sample_bind n cont ih =>
    simp only [closed,ProbOracleComp.runWith_sample_bind,PMF.map_bind] at *
    simp_rw [ih]
  | query_bind q cont ih =>
    simpa [closed,ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query,oracle,
      PMF.pure_bind] using ih []

theorem tables {ι : Type} [Fintype ι] (F : ι → PMF W) :
    ∃ table : PMF (ι → W), ∀ i, table.map (fun f => f i) = F i := by
  classical
  have partialTable (S : Finset ι) : ∃ μ : PMF (ι → W),
      ∀ i ∈ S, μ.map (fun f => f i) = F i := by
    induction S using Finset.induction_on with
    | empty => exact ⟨PMF.pure (fun _ => []),by simp⟩
    | @insert a S ha ih =>
      obtain ⟨μ,hμ⟩ := ih
      refine ⟨μ.bind fun f => (F a).map (Function.update f a),?_⟩
      intro i hi
      rw [PMF.map_bind]
      rcases Finset.mem_insert.mp hi with rfl|hi
      · simp [PMF.map_comp,Function.comp_def]
        exact PMF.map_id _
      · have hn : i ≠ a := fun e => ha (e ▸ hi)
        simpa [PMF.map_comp,Function.comp_def,Function.update_of_ne hn,
          ← PMF.bind_pure_comp] using hμ i hi
  obtain ⟨μ,hμ⟩ := partialTable Finset.univ
  exact ⟨μ,fun i => hμ i (Finset.mem_univ _)⟩

theorem factor (lens : Finset ℕ) (T : ℕ) (P : Program) :
    ∃ D : PMF (Plan lens), ∀ r : W → W, (∀ m, UHF.IsMsg lens m → (r m).length ≤ T) →
      ProbOracleComp.runWith (oracle lens r) P none = D.map (evaluate r) := by
  classical
  induction P using ProbOracleComp.induction with
  | pure a =>
    refine ⟨PMF.pure (none,fun _ => a),?_⟩
    intro r hr
    simp [evaluate]
  | sample_bind n cont ih =>
    choose D hD using ih
    refine ⟨(ProbComp.eval (ProbComp.unifFin n)).bind D,?_⟩
    intro r hr
    rw [ProbOracleComp.runWith_sample_bind,PMF.map_bind]
    exact congrArg (PMF.bind _) (funext fun i => hD i r hr)
  | query_bind q cont ih =>
    by_cases hv : UHF.IsMsg lens q.2
    · let F := fun t : Relay.WordLe T => closed (cont t.val)
      obtain ⟨table, marginal⟩ := tables F
      let plan := fun (f : Relay.WordLe T → W) =>
        (some (⟨q.2,hv⟩ : HashPrediction.Msg lens),
          fun t : W => if h : t.length ≤ T then f ⟨t,h⟩ else [])
      refine ⟨table.map plan,?_⟩
      intro r hr
      simp only [ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query,oracle,
        Option.isNone_none,Bool.true_and,decide_eq_true_eq,if_pos hv, PMF.pure_bind,PMF.map_comp]
      rw [used]
      let tag : Relay.WordLe T := ⟨r q.2,hr _ hv⟩
      have hm : table.map (fun f => f tag) = F tag := marginal tag
      change (F tag).map _ = _
      rw [← hm,PMF.map_comp]
      apply congrArg (fun g => table.map g)
      funext f
      simp [Function.comp_def,plan,evaluate,tag,hr _ hv]
    · obtain ⟨D,hD⟩ := ih []
      refine ⟨D,?_⟩
      intro r hr
      simpa [ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query,oracle,hv]
        using hD r hr

end Foundations.HashAuthOneQuery
