import Definitions.Def_Foundations_BLSAggregateBounded

/-! # Executing the original forger on the joint signing and dictionary state
Both simulations use exactly the forger's own transition system. The last
lookup starts with the same dictionary stored by its last oracle call. -/
namespace Foundations.BLSSharedHost
open SigabaNeo Cslib ROM Pairing BLSGroupROM BLSArithmetic
variable {I : Type} [Fintype I] [DecidableEq I] (P : Certified.Params) (code : I ↪ Word)

abbrev State (I K : Type) (P : Certified.Params) := List I × List (K × Entry P)

noncomputable def step {K : Type} [BEq K] {ops : ℕ} (D : PMF (Entry P))
    (h : Fin ops × Word → List I → BLSOnlineReduction.Client K P (Word × List I))
    (q : Fin ops × Word) (s : State I K P) : PMF (Word × State I K P) :=
  (ProbOracleComp.runWith (memoize (fun _ : K => D)) (h q s.1) s.2).map
    (fun ⟨⟨a,b⟩,c⟩ => (a,b,c))

noncomputable def single (D : PMF (Entry P)) (Q : ℕ) (A : Machine 2) (u v : BasePoint) (pk : Word) :=
  (A.runWith (step P D (BLSOnlineReduction.handle P code Q u v)) pk ([],[])).bind fun o =>
    (ProbOracleComp.runWith (memoize (fun _ : I => D)) (BLSOnlineReduction.final P code u o.1) o.2.2).map Prod.fst

theorem single_law (D : PMF (Entry P)) (Q : ℕ) (A : Machine 2) (u v : BasePoint) (pk : Word) :
    BLSOnlineReduction.solve P code D Q A u v pk = single P code D Q A u v pk := by
  unfold BLSOnlineReduction.solve BLSOnlineReduction.client BLSOnlineReduction.play
  rw [ProbOracleComp.runWith_bind,ProbOracleComp.runWith_run_interpret,PMF.bind_map,PMF.map_bind]
  rfl

noncomputable def aggregate (D : PMF (Entry P)) (pop : Bool) (Q N : ℕ) (pk : BLSAggregateROM.Key P)
    (u v : BasePoint) (A : Machine (if pop then 3 else 2)) (T : Transfer P) :=
  let O := memoize (fun _ : BLSAggregateClient.Idx P I => D)
  (ProbOracleComp.runWith O (BLSAggregateClient.start P pop pk u) []).bind fun init =>
    (A.runWith (step P D (BLSAggregateClient.handler P code pop Q pk u v)) init.1 ([],init.2)).bind fun o =>
      (ProbOracleComp.runWith O (BLSAggregateClient.last P code pop N pk o.1) o.2.2).bind fun r =>
        BLSAggregateClient.output P pop T r.1

theorem aggregate_law (D : PMF (Entry P)) (pop : Bool) (Q N : ℕ) (pk : BLSAggregateROM.Key P)
    (u v : BasePoint) (A : Machine (if pop then 3 else 2)) (T : Transfer P) :
    BLSAggregateOnline.solve P code D pop Q N pk u v A T = aggregate P code D pop Q N pk u v A T := by
  unfold BLSAggregateOnline.solve BLSAggregateClient.client BLSAggregateClient.play aggregate
  simp only [ProbOracleComp.runWith_bind,ProbOracleComp.runWith_run_interpret,PMF.bind_map,PMF.bind_bind,
    Function.comp_def]
  rfl

end Foundations.BLSSharedHost
