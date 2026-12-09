import Definitions.Def_Foundations_OAEPSharedPorts
/-! Exact transfer of the lazy OAEP+ CCA experiment to the single eager
table, followed by the adaptive sparse-validation comparison. The result
uses the original public-key generator, client input and replay policy. -/
namespace Foundations.OAEPOriginalCompletion
open SigabaNeo Cslib Cslib.Probability ROM OAEPGuardedGame OAEPPlusROM OAEPJournalInterpreter
open OAEPSharedPorts OAEPChecksumTables OAEPTDFPublicSearch
open scoped ENNReal

theorem fixed (sa : Bool) (w : Widths) (F I : Word → Word) (b : Bool) (A : Machine 3) (x : Word) :
    (ROM.runAdversary (params w) A (scheme (fun m => decide (m.length=w.msg))
        (OAEPSharedPorts.enc sa w F) (OAEPSharedPorts.dec sa w F I) b) x ([],empty)).map Prod.fst =
    (tables w).bind (fun t => (A.runWith (single sa w F I b) x ([],t)).map Prod.fst) := by
  rw [←lazy_ports]
  let svc := OAEPSharedPorts.svc sa w F I b
  have eq := adaptive (params w) svc (A.machine.runOracle A.time x) []
  have obs := congrArg (PMF.map Prod.fst) eq
  rw [PMF.map_comp,PMF.map_bind] at obs
  apply obs.trans
  apply Probability.PMF.bind_congr_on_support;intro t _
  let O := fun i s => eager (params w) t (svc i s)
  have project := ProbOracleComp.runWith_map_state O (single sa w F I b) (fun s => (s,t))
    (eager_ports sa w t F I b) (A.machine.runOracle A.time x) []
  have out := congrArg (PMF.map Prod.fst) project
  rw [PMF.map_comp] at out
  exact out

noncomputable def eagerGame (w : Widths) (D : Trapdoor) (A : Machine 3) (b : Bool) :=
  (TDF.keyGen D.t D.impl).bind fun k => (tables w).bind fun t =>
    (A.runWith (single false w (forward D k.1) (inverse D k.2) b)
      (encodeTuple [TDF.paramsWord D.t,unary w.msg,unary w.seed,unary w.tag,k.1]) ([],t)).map Prod.fst

theorem plus (w : Widths) (D : Trapdoor) (A : Machine 3) (b : Bool) :
    (OAEPPlusROM.game w D A b).map Prod.fst=eagerGame w D A b := by
  unfold OAEPPlusROM.game eagerGame
  rw [PMF.map_bind]
  apply Probability.PMF.bind_congr_on_support;intro k _
  rw [←fixed]
  have lif (y : Word) : (StateT.lift (PMF.pure y) : ROM.Game Word)=pure y := by
    funext st;simp [StateT.lift,StateT.pure,bind,pure]
  dsimp only
  simp only [OAEPSharedPorts.enc,OAEPSharedPorts.dec,forward_law,inverse_law,Bool.false_eq_true,ite_false,
    lif,pure_bind]
  rfl

noncomputable def sparse (sa : Bool) (w : Widths) (F I : Word → Word) (A : Machine 3) (b : Bool)
    (input : Word) :=
  (tables w).bind fun a => (A.runWith (OAEPCheckCommands.handler
    (OAEPChecksumClient.choose sa w (g sa w a) (h w a) F I (OAEPHonestChecks.rawAt w a) b)
    (FOFalsePositive.lazy (OAEPChecksumClient.coins w) (OAEPChecksumClient.commit w)
      (fun c : OAEPChecksumClient.Claim w => c.map Prod.fst) none)) input ([],fun _ => none)).map Prod.fst

theorem plus_sparse (w : Widths) (D : Trapdoor) (A : Machine 3) (b : Bool) :
    CloseTo ((OAEPPlusROM.game w D A b).map Prod.fst)
      ((TDF.keyGen D.t D.impl).bind fun k => sparse false w (forward D k.1) (inverse D k.2) A b
        (encodeTuple [TDF.paramsWord D.t,unary w.msg,unary w.seed,unary w.tag,k.1]))
      (A.time*((2:ℝ≥0∞)^w.tag)⁻¹) := by
  rw [plus]
  exact CloseTo.bind_right _ (fun k _ => (OAEPChecksumTables.coupled false w (forward D k.1)
    (inverse D k.2) b A _).symm)
end Foundations.OAEPOriginalCompletion
