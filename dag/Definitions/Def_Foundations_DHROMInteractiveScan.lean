import Definitions.Def_Foundations_DHROMInteractiveLog

/-! # Decision-assisted extraction from an adaptive mixed ROM transcript
The transformed program makes the original client's live requests, then
tests candidate secret fields against the receiver decision port. For any
public identities and other fields with the prescribed arity, a hit returns
the challenge secret with no probability loss from guessing a query. -/
namespace Foundations.DHROMInteractiveScan
open SigabaNeo Cslib ROM DHSigncryptionROM DLog DHROMInteractiveLog
variable {k : ℕ}

def checkLog (op : Fin k) (u : Word) : List Word → Client k (Option Word)
  | [] => pure none
  | z::zs => do
    let a ← ProbOracleComp.query (op.castSucc,encodeTuple [u,z])
    if a=[true] then pure (some z) else checkLog op u zs

noncomputable def client {α : Type} (op : Fin k) (u : Word) (arity slot : ℕ) (C : Client k α) :=
  (recordCalls C []) >>= fun r => checkLog op u (DHDecisionScan.fields arity slot r.2)

theorem scanLaw (h : ROM.Params) (G : GroupDesc) (e : Fin k → ℕ) (op : Fin k) (u : Word)
    (zs : List Word) (s : State × Unit) :
    ProbOracleComp.runWith (DHROMDecisionHash.host (ROM.hash h true) (DHROMDecisionAdversary.decision G e))
      (checkLog op u zs) s=PMF.pure (zs.find? (fun z => test G (e op) (encodeTuple [u,z]) == [true]),s) := by
  induction zs with
  | nil => simp [checkLog,ProbOracleComp.runWith_pure]
  | cons z zs ih =>
    have route : DHROMDecisionHash.route op.castSucc=some op := by
      simp [DHROMDecisionHash.route,op.isLt]
    by_cases ok : test G (e op) (encodeTuple [u,z])=[true] <;>
      simp [checkLog,ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query,DHROMDecisionHash.host,
        route,DHROMDecisionAdversary.decision,ok,ih,List.find?,beq_eq_false_iff_ne] <;> simp [beq_eq_false_iff_ne.mpr ok]

theorem game {α : Type} (h : ROM.Params) (G : GroupDesc) (e : Fin k → ℕ) (op : Fin k)
    (u : Word) (arity slot : ℕ) (C : Client k α) :
    let H := DHROMDecisionHash.host (ROM.hash h true) (DHROMDecisionAdversary.decision G e)
    ProbOracleComp.runWith H (client op u arity slot C) (empty,()) =
      (ProbOracleComp.runWith H C (empty,())).map fun r =>
        (extract G u (e op) arity slot r.2.1.publicLog,r.2) := by
  intro H
  unfold client
  rw [ProbOracleComp.runWith_bind]
  change (ProbOracleComp.runWith H (recordCalls C (empty,()).1.publicLog) (empty,())).bind _=_
  rw [recorded,PMF.bind_map,←PMF.bind_pure_comp]
  apply congrArg (PMF.bind _)
  funext z
  exact scanLaw h G e op u _ _

theorem hit {α : Type} (h : ROM.Params) (G : GroupDesc) (inj : Function.Injective (fun j : G.Exp => G.elt j.val))
    (e : Fin k → ℕ) (op : Fin k) (a : G.Exp) (arity slot : ℕ) (C : Client k α) :
    let H := DHROMDecisionHash.host (ROM.hash h true) (DHROMDecisionAdversary.decision G e)
    prob (ProbOracleComp.runWith H C (empty,())) (fun r =>
      ∃ pre post : List Word,pre.length=slot ∧ pre.length+1+post.length=arity ∧
        encodeTuple (pre++shared G a.val (e op)::post)∈r.2.1.publicLog) ≤
    prob (ProbOracleComp.runWith H (client op (G.elt a.val) arity slot C) (empty,()))
      (fun r => r.1=some (shared G a.val (e op))) := by
  intro H
  rw [game]; unfold prob; rw [PMF.toOuterMeasure_map_apply]
  apply ENNReal.toReal_mono (Probability.PMF.toOuterMeasure_ne_top _ _)
  apply MeasureTheory.OuterMeasure.mono
  rintro r ⟨pre,post,rfl,rfl,found⟩
  exact extract_hit G inj a _ pre post _ found
end Foundations.DHROMInteractiveScan
