import Definitions.Def_Foundations_EnhancedDigestSignature

/-! # Adaptive one-time signing with enhanced target collision resistance

Boneh–Shoup §14.1.1. The target adversary generates keys and runs the
forger's first phase before the independent challenge salt is drawn. It signs
the corresponding digest locally and returns the forged salt and message.
The signature adversary requests exactly one digest signature from its host.
No guessing factor is needed. -/
namespace Foundations.EnhancedDigestGame
open Cslib SigabaNeo EnhancedDigestSignature
variable {State : Type}

structure Attacker (State : Type) where
  first : W → ProbComp (W × State)
  finish : State → W → W → ProbComp (W × W × W)

abbrev SigReply := fun _ : W => W
abbrev Log := W × W × W × W × W × W

noncomputable def wrapper (H : W → W → W) (salt : ProbComp W) (A : Attacker State) (pk : W) :
    ProbOracleComp SigReply Log := do
  let (m,s) ← ProbOracleComp.sample (A.first pk)
  let r ← ProbOracleComp.sample salt
  let sig ← ProbOracleComp.query (spec := SigReply) (H r m)
  let (m',r',v) ← ProbOracleComp.sample (A.finish s r sig)
  pure (m,r,m',r',v,pk)

noncomputable def oracle (sign : W → W → ProbComp W) (sk : W) (m : W) (st : Unit) :=
  (sign sk m).eval.map fun σ => (σ,st)

noncomputable def real (H : W → W → W) (salt : ProbComp W) (sign : W → W → ProbComp W)
    (A : Attacker State) (pk sk : W) : ProbComp Log := do
  let (m,s) ← A.first pk
  let r ← salt
  let sig ← sign sk (H r m)
  let (m',r',v) ← A.finish s r sig
  pure (m,r,m',r',v,pk)

theorem signature_sim (H : W → W → W) (salt : ProbComp W) (sign : W → W → ProbComp W)
    (A : Attacker State) (pk sk : W) :
    (ProbOracleComp.runWith (oracle sign sk) (wrapper H salt A pk) ()).map Prod.fst =
    (real H salt sign A pk sk).eval := by
  simp [wrapper,oracle,real,ProbOracleComp.runWith_bind,ProbOracleComp.runWith_sample,
    ProbOracleComp.runWith_query,ProbOracleComp.runWith_pure,ProbComp.eval_bind,ProbComp.eval_pure,
    PMF.bind_map,PMF.map_bind,PMF.map_comp,Function.comp_def,Prod.map_def]

noncomputable def target (keys : ProbComp (W × W)) (A : Attacker State) : ProbComp (W × W × W × State) := do
  let (pk,sk) ← keys
  let (m,s) ← A.first pk
  pure (m,pk,sk,s)

noncomputable def collide (H : W → W → W) (sign : W → W → ProbComp W) (A : Attacker State)
    (state : W × W × W × State) (r : W) : ProbComp (W × W) := do
  let (m,_,sk,s) := state
  let sig ← sign sk (H r m)
  let (m',r',_) ← A.finish s r sig
  pure (r',m')

def accepted (H : W → W → W) (V : W → W → W → Bool) : Log → Bool
  | (m,_,m',r',v,pk) => decide (m'≠m) && V pk (H r' m') v

def freshDigest (H : W → W → W) (V : W → W → W → Bool) : Log → Bool
  | (m,r,m',r',v,pk) => decide (H r m≠H r' m') && V pk (H r' m') v

def hit (H : W → W → W) (r m : W) (out : W × W) :=
  decide ((r,m)≠out ∧ H r m=H out.1 out.2)

def collision (H : W → W → W) : Log → Bool
  | (m,r,m',r',_,_) => hit H r m (r',m')

theorem target_sim (H : W → W → W) (salt : ProbComp W) (keys : ProbComp (W × W))
    (sign : W → W → ProbComp W) (A : Attacker State) :
    ((target keys A).eval.bind fun state => salt.eval.bind fun r =>
      ((collide H sign A state r).eval.map (hit H r state.1))) =
    (keys.eval.bind fun (pk,sk) => (real H salt sign A pk sk).eval).map (collision H) := by
  simp [target,collide,real,collision,ProbComp.eval_bind,ProbComp.eval_pure,PMF.bind_bind,
    PMF.pure_bind,PMF.map_bind,PMF.pure_map,PMF.map_comp,Function.comp_def]

theorem advantage (H : W → W → W) (V : W → W → W → Bool) (salt : ProbComp W)
    (keys : ProbComp (W × W)) (sign : W → W → ProbComp W) (A : Attacker State) :
    let game := keys.eval.bind fun (pk,sk) => (real H salt sign A pk sk).eval
    let sig := keys.eval.bind fun (pk,sk) =>
      (ProbOracleComp.runWith (oracle sign sk) (wrapper H salt A pk) ()).map Prod.fst
    let tcr := (target keys A).eval.bind fun state => salt.eval.bind fun r =>
      ((collide H sign A state r).eval.map (hit H r state.1))
    (game.map (accepted H V)) true ≤ (sig.map (freshDigest H V)) true + tcr true := by
  dsimp only
  simp_rw [signature_sim,target_sim]
  let μ := keys.eval.bind fun (pk,sk) => (real H salt sign A pk sk).eval
  change (μ.map _) true ≤ (μ.map _) true + (μ.map _) true
  simp only [← PMF.toOuterMeasure_apply_singleton,PMF.toOuterMeasure_map_apply]
  refine (μ.toOuterMeasure.mono (s₂ := (freshDigest H V ⁻¹' {true}) ∪ (collision H ⁻¹' {true})) ?_).trans
    (MeasureTheory.measure_union_le (μ := μ.toOuterMeasure) _ _)
  rintro ⟨m,r,m',r',v,pk⟩ hv
  change accepted H V _ = true at hv
  change freshDigest H V _ = true ∨ collision H _ = true
  by_cases he : H r m=H r' m' <;> simp_all [accepted,freshDigest,collision,hit] <;> tauto

end Foundations.EnhancedDigestGame
