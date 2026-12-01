import Definitions.Def_Foundations_IDSeedPort
import Definitions.Def_Foundations_HaltKit
/-! # One public-input attacker compiled before the key is generated
A private startup request submits the input to a randomized initializer.
The original attacker then resumes on that very input. The raw interpreter
remains total on every word and the startup request never calls the host. -/
namespace Foundations.IDRuntimeWrapper
open SigabaNeo Cslib IDRawWrapper
abbrev W := List Bool
noncomputable def driver {n : ℕ} (A : Machine n) (N : ℕ) := InSubmit.submit (ThresholdOracleClock.machine A) N
noncomputable def startup {n m : ℕ} (c : Code n m) (M : Machine) (N : ℕ) (op : Fin m) : Code (n+1) m :=
  ⟨Fin.lastCases (GlueP.wordMP []) c.pre, Fin.lastCases (IDSeedPort.applySeed M N) c.post,
    Fin.lastCases op c.port,c.lim⟩
noncomputable def machine {n m : ℕ} (c : Code n m) (M : Machine) (N : ℕ) (op : Fin m) (A : Machine n) :=
  IDRawWrapper.machine (startup c M N op) (driver A N) []
theorem run {n m : ℕ} {τ : Type} (c : Code n m) (M : Machine) (N : ℕ) (op : Fin m) (A : Machine n)
    (O : Fin m × W → StateT τ PMF W) (x : W) (hx : x.length≤N) (t : τ) :
    (machine c M N op A).runWith O x t=
      (M.run x).bind (fun w => (A.runWith (joint c O) x (w,t)).map (fun a => (a.1,a.2.2))) := by
  let code := startup c M N op
  let host := joint code O
  have orig : (fun q : Fin n × W => host (q.1.castSucc,q.2))=joint c O := by
    funext q s
    simp only [host,code,joint,startup,Fin.lastCases_castSucc]
  have first : host (Fin.last n,x) ([],t)=(M.run x).map (fun w => ([],w,t)) := by
    simp only [host,code,joint,startup,Fin.lastCases_last,IDRawPorts.step,GlueP.run_wordMP,PMF.pure_bind]
    change (IDSessionHandler.serve _ _ _ _ _ none O t).map _=_
    simp only [IDSessionHandler.serve,IDSeedPort.seed M N x hx,PMF.map_comp,Function.comp_def]
    apply congrArg (fun f => PMF.map f _)
    funext w
    rw [(IDReturnFrames.pair [] w).1,(IDReturnFrames.pair [] w).2]
  rw [machine,IDRawWrapper.run]
  change ((driver A N).runWith host x ([],t)).map _=_
  rw [driver,InSubmit.runWith_submit_le _ N host x hx _ (fun v _ => ThresholdOracleClock.halts A _ x v.2),
    first,PMF.bind_map,PMF.map_bind,orig]
  simp only [Function.comp_apply,ThresholdOracleClock.law]
end Foundations.IDRuntimeWrapper
