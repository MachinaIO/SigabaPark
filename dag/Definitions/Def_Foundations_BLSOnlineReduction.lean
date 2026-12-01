import Definitions.Def_Foundations_BLSReferenceBound
import CslibFrontier.Languages.Probabilistic.Oracle.Norm

/-! # On-demand private random table for the BLS co-CDH reduction

The signing port, hash port, and final extraction read one private table.
The input to the client contains only the two base-group challenge points
and the public key. Memoization samples a coordinate on its first access. -/
namespace Foundations.BLSOnlineReduction
open SigabaNeo Cslib Pairing BLSGroupROM BLSArithmetic BLSExtraction BLSSimulation ROM
variable {I : Type} [Fintype I] [DecidableEq I]
variable (P : Certified.Params) (code : I ↪ Word)
abbrev Client (I : Type) (P : Certified.Params) := ProbOracleComp (fun _ : I => Entry P)
abbrev Public := ProbOracleComp (fun _ : Fin 2 × Word => Word)

noncomputable def handle (Q : ℕ) (u v : BasePoint) (q : Fin 2 × Word)
    (s : List I) : Client I P (Word × List I) :=
  match decodeBy code q.2 with
  | none => pure ([],s)
  | some i => do
    let e ← ProbOracleComp.query i
    if q.1 = 1 then return (hashWord P v e.1 e.2,s)
    if s.length < Q then
      return ((if e.1 then [] else P.val.curve.encPoint (P.val.curve.smul e.2.val u)),i::s)
    return ([],s)

noncomputable def final (u : BasePoint) (w : Word) : Client I P Word :=
  match decodeArgs 2 w with
  | some [m,sig] =>
    match decodeBy code m with
    | some i => do
      let e ← ProbOracleComp.query i
      let A := (CurveScalar.machine P.val.curve P.val.q.log2).M
      ProbOracleComp.sample (A.machine.run (ProbComp.uniform Bool) (fun o => o.elim0) A.time
        (extractInput P u e.2 sig))
    | none => pure []
  | _ => pure []

noncomputable def play {T : Type} (Q : ℕ) (u v : BasePoint) (C : Public T) (s : List I) :
    Client I P (T × List I) :=
  (OracleComp.interpret (m := StateT (List I) (Client I P))
    (OracleComp.sumHandler (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n)))
      (handle P code Q u v)) C).run s

noncomputable def client (Q : ℕ) (A : Machine 2) (u v : BasePoint) (pk : Word) : Client I P Word := do
  let (w,_) ← play P code Q u v (A.machine.runOracle A.time pk) []
  final P code u w

noncomputable def evaluate {T : Type} (f : I → Entry P) (C : Client I P T) :=
  OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle (fun i => PMF.pure (f i))) C

theorem fixed_step (Q : ℕ) (u v : BasePoint) (f : I → Entry P) (q : Fin 2 × Word) (s : List I) :
    evaluate P f (handle P code Q u v q s) =
      simulated P code Q u v (fun i => (f i).1) (fun i => (f i).2) q s := by
  unfold handle evaluate simulated reply
  cases hi : decodeBy code q.2 with
  | none => rfl
  | some i =>
    simp only [OracleComp.evalWith_bind,ProbOracleComp.query,OracleComp.evalWith_query,
      OracleComp.sumHandler,PMF.pure_bind]
    by_cases hq : q.1=1 <;> by_cases hs : s.length<Q <;> simp [hq,hs]

theorem fixed_final (u : BasePoint) (f : I → Entry P) (w : Word) :
    evaluate P f (final P code u w) = BLSReference.finish P code u (fun i => (f i).2) w := by
  unfold final BLSReference.finish evaluate
  split
  next m sig h =>
    rw [h]
    dsimp only
    split
    next i h =>
      rw [h]
      simp only [OracleComp.evalWith_bind,ProbOracleComp.query,OracleComp.evalWith_query,
        OracleComp.sumHandler,PMF.pure_bind,OracleComp.evalWith,OracleComp.interpret_bind,OracleComp.interpret_query,Probability.PMF.monad_bind_eq_bind,ProbOracleComp.interpret_sample]
      rfl
    next h => rw [h]; rfl
  next o h =>
    split
    · rename_i m sig he
      exact False.elim (h m sig he)
    · rfl

theorem fixed (Q : ℕ) (A : Machine 2) (u v : BasePoint) (pk : Word) (f : I → Entry P) :
    evaluate P f (client P code Q A u v pk) =
      (A.runWith (simulated P code Q u v (fun i => (f i).1) (fun i => (f i).2)) pk []).bind
        (fun o => BLSReference.finish P code u (fun i => (f i).2) o.1) := by
  unfold client evaluate play
  rw [OracleComp.evalWith_bind,ProbOracleComp.evalWith_run_interpret]
  change (ProbOracleComp.runWith (fun q s => evaluate P f (handle P code Q u v q s))
    _ []).bind (fun o => evaluate P f (final P code u o.1)) = _
  simp_rw [fixed_step,fixed_final]
  rfl

def unzip : (I → Entry P) ≃ ((I → Bool) × (I → Scalar P)) where
  toFun f := (fun i => (f i).1,fun i => (f i).2)
  invFun f i := (f.1 i,f.2 i)
  left_inv _ := rfl
  right_inv _ := rfl

theorem table_law (Q : ℕ) :
    (Probability.PMF.pi (fun _ : I => privateLaw P (BLSMarking.coin Q))).map (unzip P) =
      (BLSReference.markLaw (I := I) Q).bind (fun marks => (BLSReference.maskLaw P).map (marks,·)) := by
  ext f
  rw [Probability.PMF.map_equiv_apply,Probability.PMF.bind_map_prodMk_apply]
  simp only [BLSReference.markLaw,BLSReference.maskLaw,Probability.PMF.pi_apply,
    privateLaw,Probability.PMF.bind_map_prodMk_apply,Finset.prod_mul_distrib]
  rfl

noncomputable def solve (D : PMF (Entry P)) (Q : ℕ) (A : Machine 2) (u v : BasePoint) (pk : Word) :=
  (ProbOracleComp.runWith (memoize (fun _ : I => D)) (client P code Q A u v pk) []).map Prod.fst

theorem exact_law (Q : ℕ) (A : Machine 2) (u v : BasePoint) (pk : Word) :
    solve P code (privateLaw P (BLSMarking.coin Q)) Q A u v pk =
      BLSReference.solver P code Q A u v pk := by
  rw [solve,←RandomOracle.interpret_prob_eq_memoize]
  change (Probability.PMF.pi _).bind (fun f => evaluate P f (client P code Q A u v pk)) = _
  simp_rw [fixed]
  have h := congrArg (fun law : PMF ((I → Bool) × (I → Scalar P)) =>
    law.bind (fun f => (A.runWith (simulated P code Q u v f.1 f.2) pk []).bind
      (fun o => BLSReference.finish P code u f.2 o.1))) (table_law P (I := I) Q)
  simp only [PMF.bind_map,PMF.bind_bind,Function.comp_def,unzip,BLSReference.solver,
    BLSReference.markLaw,BLSReference.maskLaw,Probability.PMF.monad_bind_eq_bind,Equiv.coe_fn_mk] at h ⊢
  exact h

theorem calls (Q : ℕ) (A : Machine 2) (u v : BasePoint) (pk : Word) :
    (client P code Q A u v pk).IsQueryBounded (A.time+1) := by
  unfold client
  apply OracleComp.IsCostBounded.bind (m:=1)
  · unfold play
    apply OracleComp.IsCostBounded.run_interpret _ (Turing.MultiTapePTM.query_bounds_runOracle _ _ _).1
    rintro (k|q) s
    · exact (ProbOracleComp.IsQueryBounded.sample _).bind (fun _ => .pure _ 0)
    · change (handle P code Q u v q s).IsQueryBounded 1
      unfold handle
      split
      · exact .pure _ _
      · apply OracleComp.IsCostBounded.bind (ProbOracleComp.IsQueryBounded.query _) (m:=0)
        intro e
        split <;> first | exact .pure _ _ | split <;> exact .pure _ _
  · rintro ⟨w,s⟩
    unfold final
    repeat' first | apply OracleComp.IsCostBounded.pure | split
    exact (ProbOracleComp.IsQueryBounded.query _).bind (fun _ => ProbOracleComp.IsQueryBounded.sample _)

noncomputable def onInput (Q : ℕ) (A : Machine 2) (w : Word) : PMF Word :=
  let n := 2*P.val.curve.width+1
  let k := 4*P.val.curve.width+1
  solve P code (privateLaw P (BLSMarking.coin Q)) Q A
    (readPoint P (w.take n)) (readPoint P (w.drop (n+k))) ((w.drop n).take k)

open Classical in
noncomputable def success (Q : ℕ) (A : Machine 2) : PMF Bool :=
  (Pairing.coCDHLaw P.val).bind fun (w,S) => (onInput P code Q A w).map fun v => decide (v ∈ S)

theorem challenger_bound (Q : ℕ) (A : Machine 2) :
    prob (BLSForgery.experiment P code Q A) (BLSMarking.eligible Q) ≤
      2.72*((Q:ℝ)+1) * ((success P code Q A) true).toReal := by
  simpa only [success,onInput,exact_law,BLSReference.challengerSuccess,BLSReference.onInstance]
    using BLSReference.challenger_bound P code Q A

end Foundations.BLSOnlineReduction
