import Definitions.Def_Foundations_AKEOnlineRecipientEnrollment

/-! Presampling either secret of one honest registration in the full adaptive
recipient hybrid. The external draw may be unused; rejected and corrupt calls
do not spend it. The result preserves the joint output, store and partner log. -/
namespace Foundations.AKEOnlineAdaptiveEnrollment
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOnlineTickets AKEOnlineDriver
open AKEOnlineRecipientEnrollment AKEOnlineCipherHybrid AKETicketUserHybrid

abbrev Base := Raw × List Record
def active (j : ℕ) (q : Fin 7 × W) (s : Base) : Bool :=
  decide (q.1=0) && use j s.1.1 false q.2

def width (g : Scheme) (mac : Bool) := if mac then g.mac.keyLen else g.cipher.keyLen

def placed (s : Base) (id e m : W) : W × Base :=
  let r := insertKey {s.1.1 with ticks:=s.1.1.ticks+1} id e m
  (r.1.output,(r.2,s.1.2),s.2)

noncomputable def selected (g : Scheme) (mac : Bool) (s : Base) (id k : W) :=
  if mac then (uniformWord g.cipher.keyLen).map (fun e => placed s id e k)
  else (uniformWord g.mac.keyLen).map (placed s id k)

noncomputable def original (g : Scheme) (T n stage : ℕ) (pf : Partner) (ideal : Bool) :=
  deliver (AKETicketUserHybrid.driver g T n stage) pf (uniformWord g.keyLen) static ideal

theorem selected_law (g : Scheme) (T n stage j : ℕ) (pf : Partner) (ideal mac : Bool)
    (q : Fin 7 × W) (s : Base) (on : active j q s=true) :
    (uniformWord (width g mac)).bind (selected g mac s q.2)=original g T n stage pf ideal q s := by
  obtain ⟨op,ok⟩ : q.1=0 ∧ use j s.1.1 false q.2=true := by simpa [active] using on
  have admissible : q.2∉s.1.1.honest ∧ q.2∉s.1.1.corrupt := by
    simp [use,accepts] at ok
    tauto
  obtain ⟨hh,hc⟩ := admissible
  have reg : original g T n stage pf ideal q s=
      (uniformWord g.cipher.keyLen).bind fun e => (uniformWord g.mac.keyLen).map (placed s q.2 e) := by
    simp only [original,deliver,AKETicketUserHybrid.driver,machine,missed,AKETicketMiss.seen,op]
    simp [raw,AKEOnlineDriver.step,enroll,hh,hc,insertKey,placed,PMF.map_bind,PMF.bind_map,Function.comp_def,
      op,event,← PMF.bind_pure_comp]
  rw [reg]
  cases mac
  · rfl
  · simp only [width,selected,ite_true,←PMF.bind_pure_comp]
    exact PMF.bind_comm ..

noncomputable def host (g : Scheme) (T n stage j : ℕ) (pf : Partner) (ideal mac : Bool)
    (q : Fin 7 × W) (s : Base × Option W) : PMF (W × (Base × Option W)) :=
  match s.2 with
  | some k => if active j q s.1 then
      (selected g mac s.1 q.2 k).map fun z => (z.1,z.2,none)
    else (original g T n stage pf ideal q s.1).map fun z => (z.1,z.2,some k)
  | none => (original g T n stage pf ideal q s.1).map fun z => (z.1,z.2,none)

def forget {α : Type} (r : α × (Base × Option W)) := (r.1,r.2.1)

theorem adaptive {α : Type} (g : Scheme) (T n stage j : ℕ) (pf : Partner) (ideal mac : Bool)
    (P : ProbOracleComp (fun _ : Fin 7 × W => W) α) (s : Base) :
    ((uniformWord (width g mac)).bind fun k =>
      (ProbOracleComp.runWith (host g T n stage j pf ideal mac) P (s,some k)).map forget)=
        ProbOracleComp.runWith (original g T n stage pf ideal) P s := by
  let H := host g T n stage j pf ideal mac
  let O := original g T n stage pf ideal
  have spent {β : Type} (C : ProbOracleComp (fun _ : Fin 7 × W => W) β) (st : Base) :
      (ProbOracleComp.runWith H C (st,none)).map forget=ProbOracleComp.runWith O C st := by
    have h := Relay.runWith_stateMap O H (fun u => (u,none)) (fun _ _ => rfl) C st
    rw [h,PMF.map_comp];exact PMF.map_id _
  change ((uniformWord _).bind fun k => (ProbOracleComp.runWith H P (s,some k)).map forget)=ProbOracleComp.runWith O P s
  induction P using ProbOracleComp.induction generalizing s with
  | pure a => simp [forget]
  | sample_bind m cont ih =>
    simp only [ProbOracleComp.runWith_sample_bind,PMF.map_bind]
    rw [PMF.bind_comm]
    exact congrArg _ (funext fun i => ih i s)
  | query_bind q cont ih =>
    simp only [ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query,PMF.map_bind]
    by_cases on : active j q s=true
    · simp only [H,host,on,ite_true,PMF.bind_map,Function.comp_def]
      change ((uniformWord _).bind fun k => (selected g mac s q.2 k).bind fun r =>
        (ProbOracleComp.runWith H (cont r.1) (r.2,none)).map forget)=_
      simp only [spent,←PMF.bind_bind,selected_law g T n stage j pf ideal mac q s on,O]
    · simp only [H,host,on,Bool.false_eq_true,ite_false,PMF.bind_map,Function.comp_def]
      rw [PMF.bind_comm]
      exact congrArg _ (funext fun r => ih r.1 r.2)

theorem game (g : Scheme) (n stage j : ℕ) (pf : Partner) (ideal mac : Bool) (A : Machine 7) (params : W) :
    ((uniformWord (width g mac)).bind fun k =>
      (A.runWith (host g A.time n stage j pf ideal mac) (encodeTuple [params,[]])
        (((({},[]),[]) : Base),some k)).map Prod.fst)=
      experiment (AKETicketUserHybrid.driver g A.time n stage) pf (uniformWord g.keyLen) static ideal A params := by
  have h := adaptive g A.time n stage j pf ideal mac (A.machine.runOracle A.time (encodeTuple [params,[]]))
    ((({},[]),[]) : Base)
  simpa [experiment,AKETicketUserHybrid.driver,machine,Machine.runWith,original,PMF.map_bind,PMF.map_comp,
    forget,Function.comp_def] using congrArg (PMF.map Prod.fst) h

end Foundations.AKEOnlineAdaptiveEnrollment
