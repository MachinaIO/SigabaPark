import Definitions.Def_Foundations_SigmaActiveSuffix
import Definitions.Def_Foundations_SigmaOrPublicComparison

/-! # Coupling the original native win bit to public challenge replay
Every continuation uses the same exact machine configuration and private bits.
The verifier may normalize the commitment when it builds its private state. -/
namespace Foundations.SigmaActiveRealPlay
open SigabaNeo Cslib Turing SchnorrID SigmaNativeFinalResume SigmaActiveFiveGame
open SigmaActiveVerdict (Check scored)
abbrev W := List Bool
private theorem embed {X : Type} (O : SigmaActiveTick.Q → StateT ID.GameState PMF W)
    (P : OracleComp Raw X) (s : ID.GameState) :
    ProbOracleComp.runWith O (OracleComp.interpret (fun q => ProbOracleComp.query (spec:=Raw) q) P) s =
      (OracleComp.interpret O P).run s := by
  induction P using OracleComp.induction generalizing s with
  | pure a => simp only [OracleComp.interpret_pure,ProbOracleComp.runWith_pure];rfl
  | query_bind q k ih =>
    simp only [OracleComp.interpret_bind,OracleComp.interpret_query,ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_query,StateT.run_bind,Probability.PMF.monad_bind_eq_bind]
    exact congrArg _ (funext fun a => ih a.1 a.2)

theorem interpreted (A : Machine 5) (s : Saved A) (d : ID.Params) (I : Impl ID.sig) (vk sk : W) :
    SigmaActivePhase.rest A d I vk sk (some s)=
      SigmaActiveSuffix.run d I vk sk (A.machine.runFromCoins ask s.bits s.cfg) SigmaActivePhase.after := by
  let o := active d I vk sk
  have incl := embed o (A.machine.runConfigFromCoins ask s.bits s.cfg) SigmaActivePhase.after
  simp only [MultiTapePTM.interpret_runConfigFromCoins_substitute,ask,OracleComp.interpret_query] at incl
  rw [SigmaActivePhase.rest,←SigmaActiveTick.fixed,SigmaActiveSuffix.run,MultiTapePTM.runFromCoins,
    OracleComp.interpret_map,StateT.run_map,PMF.monad_map_eq_map,PMF.map_comp]
  exact congrArg (PMF.map (fun a => a.2.won)) incl

theorem terminal (A : Machine 5) (s : Saved A) (d : ID.Params) (I : Impl ID.sig) (vk sk : W)
    {h : ℕ} (keep : W → W) (check : Check h) (G : W → W → W → Prop)
    (laws : IDDirectBridge.Laws d I h vk keep G)
    (law : ∀ t c z,check t c z=true ↔ G t (List.ofFn c) z) :
    SigmaActivePhase.rest A d I vk sk (some s)=(Probability.PMF.uniformOfFintype (Chal h)).map
      (fun c => scored check (play A s List.ofFn check c).1.2) := by
  rw [interpreted,SigmaActiveSuffix.fresh d I vk sk keep check G laws law]
  apply congrArg (fun f => PMF.map f (Probability.PMF.uniformOfFintype (Chal h)))
  exact funext fun c => congrArg (fun v => scored check v.2) (SigmaActiveFrozen.replay A s List.ofFn check c).1.symm

end Foundations.SigmaActiveRealPlay
