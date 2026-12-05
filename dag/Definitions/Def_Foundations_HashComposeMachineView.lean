import Definitions.Def_Foundations_HashComposeSecurity
import Definitions.Def_Foundations_Impl_PRPSwitch

/-! # Coin fixing a clocked word machine at a typed function oracle
Malformed word requests are handled by the codec. A fixed coin choice gives
a tree with at most A.time valid requests, including paths with repeated requests. -/
namespace Foundations.HashComposeMachineView
open SigabaNeo Cslib EncodedPRF HashComposeTrace
abbrev W := List Bool
abbrev Codec (M Y : Type) := OracleCodec (Fin 1) M (fun _ => Y)

def accept (w : W) := decide (w=[true])
noncomputable def program {M Y : Type} (c : Codec M Y) (A : Machine 1) (x : W) :=
  accept <$> c.adapt (A.machine.runOracle A.time x)

noncomputable def output {M Y : Type} (c : Codec M Y) (A : Machine 1) (x : W)
    (f : M → Y) :=
  (A.runWith (c.wordOracle (fun m => (StateT.lift (PMF.pure (f m)) : StateT Unit PMF _))) x ()).map
    (fun r => accept r.1)

theorem interpret_output {M Y : Type} (c : Codec M Y) (A : Machine 1) (x : W) (f : M → Y) :
    output c A x f =
    OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle (fun m => PMF.pure (f m))) (program c A x) := by
  rw [output,Machine.runWith,← OracleCodec.runWith_adapt,ProbOracleComp.runWith_lift,PMF.map_comp,
    program,OracleComp.interpret_map]
  rfl

theorem pure_run {M Y : Type} (a : Tree M Y) (f : M → Y) :
    OracleComp.interpret (fun m => PMF.pure (f m)) a = PMF.pure (transcript f a).1 := by
  induction a with
  | pure => rfl
  | liftBind m k ih =>
    change ((PMF.pure (f m)).bind _) = _
    rw [PMF.pure_bind]; exact ih (f m)

theorem view {M Y K : Type} [Fintype Y] (c : Codec M Y) (A : Machine 1) (x : W)
    (μ : PMF K) (table : K → M → Y) :
    μ.bind (fun k => output c A x (table k)) =
      (ProbOracleComp.coinLaw (program c A x)).bind fun ω =>
        μ.map fun k => (transcript (table k) (ProbOracleComp.fixCoins (program c A x) ω)).1 := by
  simp_rw [interpret_output]
  rw [ProbOracleComp.table_bind_interpret_eq_coinLaw_bind μ table]
  apply congrArg (PMF.bind _)
  funext ω
  simp only [pure_run,← PMF.bind_pure_comp,Function.comp_def]

theorem depth {M Y : Type} (a : Tree M Y) (Q : ℕ) (h : a.IsQueryBounded Q) (f : M → Y) :
    (record f a).2.length ≤ Q := by
  induction h with
  | pure => exact Nat.zero_le _
  | liftBind m k n _ ih => exact Nat.succ_le_succ (ih (f m))

theorem clock {M Y : Type} [Fintype Y] (c : Codec M Y) (A : Machine 1) (x : W)
    (ω : ProbOracleComp.Coins (program c A x)) (f : M → Y) :
    (record f (ProbOracleComp.fixCoins (program c A x) ω)).2.length ≤ A.time := by
  apply depth
  apply ProbOracleComp.isQueryBounded_fixCoins
  simp only [program,ProbOracleComp.IsQueryBounded,OracleComp.isCostBounded_map_iff]
  exact c.isQueryBounded_adapt (Turing.MultiTapePTM.query_bounds_runOracle _ _ _).1

end Foundations.HashComposeMachineView
