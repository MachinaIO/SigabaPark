import Definitions.Def_Foundations_IDSessionResume
/-! # Whole-run coupling of the resumed client and its chronological query trace
The equivalence is in the free oracle program, so arbitrary interactive
challenge policies and subsequent continuations preserve it. -/
namespace Foundations.IDSessionRun
open SigabaNeo Cslib IDNamedFork IDNormalHost IDSingleChallenge IDSessionResume
theorem coupling {r h : ℕ} {X : Type} (good : W → W → W → Prop)
    (u : OracleComp Raw X) (s : State r h) :
    ((OracleComp.interpret (m:=StateT _ (OracleComp _)) (IDSessionResume.step good) u).run s)=
      arrange <$> ((OracleComp.interpret (m:=StateT _ (OracleComp _)) record
        ((OracleComp.interpret (IDSingleChallenge.lowerStep good) u).run s.1)).run s.2) := by
  induction u using OracleComp.induction generalizing s with
  | pure x => simp [OracleComp.interpret_pure,arrange]
  | query_bind q k ih =>
    simp only [OracleComp.interpret_bind,OracleComp.interpret_query,StateT.run_bind]
    rw [show StateT.run (IDSessionResume.step good q) s = _ from IDSessionResume.one good q s]
    simp only [map_eq_bind_pure_comp,bind_assoc,pure_bind,Function.comp_apply]
    congr 1
    funext a
    simpa only [map_eq_bind_pure_comp,arrange] using ih a.1.1 (a.1.2,a.2)
noncomputable def client {r h : ℕ} (A : Machine 4) (x bits : W) (views : List W) (good : W → W → W → Prop) :=
  (OracleComp.interpret (m:=StateT _ (OracleComp _)) (IDSessionResume.step good)
    (A.machine.runCoins IDSingleChallenge.ask bits x)).run (initial r h views)
theorem run (r h : ℕ) (A : Machine 4) (x bits : W) (views : List W) (good : W → W → W → Prop) :
    client (r:=r) (h:=h) A x bits views good=
      arrange <$> ((OracleComp.interpret (m:=StateT _ (OracleComp _)) record
        (program (r:=r) (h:=h) A x bits views good)).run []) := coupling .. 
end Foundations.IDSessionRun
