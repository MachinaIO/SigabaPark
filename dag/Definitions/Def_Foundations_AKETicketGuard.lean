import Definitions.Def_Foundations_AKETicketMiss

/-! # Adaptive OnlineTTP hybrid aborting on a successful fresh ticket
The challenger monitors every delivery in both experiments. The guarded
experiment replaces a completed unissued ticket by the normal abort before
partner evaluation. The distinguishing gap is at most the probability that
such a ticket completes in the original execution.
-/
namespace Foundations.AKETicketGuard
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOnlineTickets AKEJournalHost AKETicketMiss

abbrev Full (g : Scheme) := Host g × List Record
noncomputable def finish (g : Scheme) (T n : ℕ) (C : Context g T n) (pf : Partner) (ideal : Bool)
    (query : Fin 7 × W) (s : Full g) (r : Event × Host g) :=
  deliver {driver g T n C with step:=fun _ _ => PMF.pure r} pf (uniformWord g.keyLen) static ideal query s

theorem route (g : Scheme) (T n : ℕ) (C : Context g T n) (pf : Partner) (ideal : Bool)
    (query : Fin 7 × W) (s : Full g) :
    (step g T n C query s.1).bind (finish g T n C pf ideal query s)=
      deliver (driver g T n C) pf (uniformWord g.keyLen) static ideal query s := by
  unfold finish deliver
  simp only [PMF.pure_bind]
  rfl

noncomputable def call (g : Scheme) (T n : ℕ) (C : Context g T n) (pf : Partner) (ideal strict : Bool)
    (q : Fin 7 × W) (s : Full g) :=
  (step g T n C q s.1).bind fun r =>
    match missing n q s.1 with
    | some a =>
      let hit := r.1.finished.isSome
      (finish g T n C pf ideal q s (if strict && hit then denied s.1 a else r)).map fun z => (z.1,z.2,hit)
    | none => (finish g T n C pf ideal q s r).map fun z => (z.1,z.2,false)

theorem erase (g : Scheme) (T n : ℕ) (C : Context g T n) (pf : Partner) (ideal : Bool)
    (q : Fin 7 × W) (s : Full g) :
    (call g T n C pf ideal false q s).map (Prod.map id Prod.fst)=
      deliver (driver g T n C) pf (uniformWord g.keyLen) static ideal q s := by
  rw [←route,call,PMF.map_bind]
  apply Probability.PMF.bind_congr_on_support
  intro r _
  cases h : missing n q s.1 <;> simp [PMF.map_comp,Function.comp_def] <;> exact PMF.map_id _

theorem agreement (g : Scheme) (T n : ℕ) (C : Context g T n) (pf : Partner) (ideal : Bool) :
    ProbOracleComp.IdenticalUntilBad (OracleComp.withBadFlag (call g T n C pf ideal false))
      (OracleComp.withBadFlag (call g T n C pf ideal true)) OracleComp.FlagBad := by
  apply ProbOracleComp.identicalUntilBad_withBadFlag
  intro q s w t
  simp only [call,PMF.bind_apply]
  apply tsum_congr;intro r
  cases h : missing n q s.1 with
  | none => rfl
  | some a =>
    cases b : r.1.finished.isSome <;> simp [PMF.map_apply]

noncomputable def monitor (g : Scheme) (n : ℕ) (A : Machine 7) (C : Context g A.time n)
    (pf : Partner) (ideal strict : Bool) (params : W) :=
  A.runWith (OracleComp.withBadFlag (call g A.time n C pf ideal strict)) (encodeTuple [params,[]])
    ((({},empty g),[]),false)

theorem genuine (g : Scheme) (n : ℕ) (A : Machine 7) (C : Context g A.time n)
    (pf : Partner) (ideal : Bool) (params : W) :
    (monitor g n A C pf ideal false params).map Prod.fst =
      experiment (AKEOnlineDriver.driver g n) pf (uniformWord g.keyLen) static ideal A params := by
  rw [←game g n A C pf ideal params]
  let orig := deliver (driver g A.time n C) pf (uniformWord g.keyLen) static ideal
  have h := ProbOracleComp.runWith_withBadFlag_map_fst (call g A.time n C pf ideal false) orig
    (erase g A.time n C pf ideal) (A.machine.runOracle A.time (encodeTuple [params,[]]))
    ((({},empty g),[]) : Full g) false
  simpa [monitor,experiment,driver,orig,Machine.runWith,PMF.map_comp,Function.comp_def] using congrArg (PMF.map Prod.fst) h

theorem gap (g : Scheme) (n : ℕ) (A : Machine 7) (C : Context g A.time n)
    (pf : Partner) (ideal : Bool) (params : W) :
    |((experiment (AKEOnlineDriver.driver g n) pf (uniformWord g.keyLen) static ideal A params) [true]).toReal -
      (((monitor g n A C pf ideal true params).map Prod.fst) [true]).toReal| ≤
      prob (monitor g n A C pf ideal false params) (fun r => r.2.2=true) := by
  rw [←genuine g n A C pf ideal params]
  have h := (agreement g A.time n C pf ideal).abs_sub_le (A.machine.runOracle A.time (encodeTuple [params,[]]))
    (((( {},empty g),[]),false) : Full g × Bool) (fun r => PMF.pure r.1) [true]
  simpa only [monitor,Machine.runWith,prob,OracleComp.FlagBad,PMF.map,Function.comp_def] using h

end Foundations.AKETicketGuard
