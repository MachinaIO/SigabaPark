import Definitions.Def_Foundations_IDResumedGame
/-! # Joint state kernel for an arbitrary stateful challenge oracle
The continuation receives the complete next state of the external challenger
along with the local registers; the interpretation preserves their dependence. -/
namespace Foundations.IDSessionKernel
open SigabaNeo Cslib IDNamedFork IDNormalHost IDSingleChallenge IDSessionResume
variable {τ : Type} {r h : ℕ}
abbrev O (τ : Type) (h : ℕ) := W → StateT τ PMF (C h)
noncomputable def encoded (o : O τ h) (q : Fin 1 × W) (t : τ) := (o q.2 t).map (fun a => (List.ofFn a.1,a.2))
noncomputable def joint (o : O τ h) (g : W → W → W → Prop) (q : Fin 4 × W) (s : State r h × τ) : PMF (W × State r h × τ) :=
  let resume := fun c t => let a := next g q.1 q.2 s.1 c; (a.1,a.2,t)
  match IDChallengePort.request q.1 q.2 s.1.1.1.1 s.1.1.1.2 with
  | none => PMF.pure (resume (fun _ => false) s.2)
  | some w => (o w s.2).map fun (c : C h × τ) => resume c.1 c.2
theorem one (o : O τ h) (g : W → W → W → Prop) (q : Fin 4 × W) (s : State r h) (t : τ) :
    joint o g q (s,t)=(OracleComp.interpret (m:=StateT _ PMF) o (IDSessionResume.step g q s) t).map
      (fun a => (a.1.1,a.1.2,a.2)) := by
  cases e : IDChallengePort.request q.1 q.2 s.1.1.1 s.1.1.2 with
  | none =>
    simp only [joint,IDSessionResume.step,e,OracleComp.interpret_pure]
    change _ = PMF.map _ (PMF.pure _)
    rw [PMF.pure_map]
  | some w =>
    simp only [joint,IDSessionResume.step,e,OracleComp.interpret_map,OracleComp.interpret_query]
    change _ = PMF.map _ (PMF.map _ (o w t))
    rw [PMF.map_comp];rfl
theorem full {X : Type} (o : O τ h) (g : W → W → W → Prop) (u : OracleComp Raw X) (s : State r h) (t : τ) :
    ((OracleComp.interpret (m:=StateT _ PMF) (joint o g) u).run (s,t))=
      (OracleComp.interpret (m:=StateT _ PMF) o
        ((OracleComp.interpret (m:=StateT _ (OracleComp _)) (IDSessionResume.step g) u).run s) t).map
          (fun a => (a.1.1,a.1.2,a.2)) := by
  induction u using OracleComp.induction generalizing s t with
  | pure x => simp only [OracleComp.interpret_pure];change _ = PMF.map _ (PMF.pure _);rw [PMF.pure_map];rfl
  | query_bind q k ih =>
    simp only [OracleComp.interpret_bind,OracleComp.interpret_query,StateT.run_bind,Probability.PMF.monad_bind_eq_bind,PMF.map_bind]
    rw [show StateT.run (joint o g q) (s,t)=_ from one o g q s t,PMF.bind_map]
    change _ = PMF.map _ ((OracleComp.interpret (m:=StateT _ PMF) o (IDSessionResume.step g q s) t).bind _)
    rw [PMF.map_bind]
    congr 1;funext a
    exact ih a.1.1 a.1.2 a.2
end Foundations.IDSessionKernel
