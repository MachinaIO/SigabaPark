import Definitions.Def_Foundations_AKEOnlineAdaptiveForgery
import Definitions.Def_Foundations_AKEOnlineRecipientEnrollment

/-! Split the full adaptive forgery event across the registered recipient
slots. Only the selected slot records MAC wins in a single-slot experiment.
Other queries use the ordinary seven-channel delivery law. -/
namespace Foundations.AKEOnlineVerificationSlots
open SigabaNeo Cslib AKEPartner AKEOnlineTickets AKEExperiment AKETicketMiss
open AKEJournalHost AKEOnlineForgeryMonitor AKEOnlineTicketForgery

def rank (T n : ℕ) (q : Fin 7 × W) {g : Scheme} (s : AKETicketGuard.Full g) : Fin (T+1) :=
  let name := (missing n q s.1).map (fun a => a.st.user)
  ⟨AKETicketUserHybrid.slot T s.1.1 (name.getD []),Nat.lt_succ_of_le (Nat.min_le_left ..)⟩

def freshState {g : Scheme} (s : AKETicketGuard.Full g) : State g := {base:=s}

private theorem probed (g : Scheme) (a : Attempt) (h : History) (ok : MAC.IsMsg g.mac (pair a).1)
    (fresh : pair a∉h) (won : Bool) :
    probe g a h won=(probe g a h false).map (fun z => (z.1,z.2.1,won || z.2.2)) := by
  have parse := CPACipher.decodeArgs_encodeTuple [(pair a).1,(pair a).2]
  change decodeArgs 2 (wire a)=_ at parse
  simp only [probe,MAC.vqOracle,MAC.verifyOp,MAC.signOp,show (1:Fin 2)≠0 by decide,ite_false,parse,
    ok,fresh,not_false_eq_true,and_self,ite_true,PMF.bind_map,PMF.map_bind,Function.comp_def,Bool.false_or]
  apply congrArg
  funext v
  cases v <;> simp [encBit,PMF.map_comp,Function.comp_def]

private theorem read_shift (g : Scheme) (n : ℕ) (q : Fin 7 × W) (s : State g) (a : Attempt)
    (miss : missing n q s.base.1=some a) :
    (readAt g s a).map (fun r => (r.1,r.2.1))=
      (readAt g (freshState s.base) a).map (fun r => (r.1,s.accepted || r.2.1)) := by
  by_cases ok : MAC.IsMsg g.mac (pair a).1
  · simp only [readAt,ok,ite_true,freshState,PMF.map_comp,Function.comp_def]
    rw [probed g a _ ok (AKEOnlineTicketForgery.fresh n q s.base.1 a miss) s.accepted,PMF.map_comp]
    rfl
  · simp [readAt,ok,freshState,PMF.map_comp,Function.comp_def]

noncomputable def pulse (g : Scheme) (T n : ℕ) (C : Context g T n) (pf : Partner) (ideal : Bool)
    (q : Fin 7 × W) (s : AKETicketGuard.Full g) :=
  (call g T n C pf ideal q (freshState s)).map fun z => (z.1,z.2.base,z.2.accepted)

theorem shift (g : Scheme) (T n : ℕ) (C : Context g T n) (pf : Partner) (ideal : Bool)
    (q : Fin 7 × W) (s : State g) :
    (call g T n C pf ideal q s).map (fun z => (z.1,z.2.base,z.2.accepted))=
      (pulse g T n C pf ideal q s.base).map (fun z => (z.1,z.2.1,s.accepted || z.2.2)) := by
  cases h : missing n q s.base.1 with
  | none => simp [pulse,call,freshState,h,PMF.map_comp,Function.comp_def]
  | some a =>
    let cont := fun (r : Option W × Bool) =>
      (AKETicketGuard.finish g T n C pf ideal q s.base (AKEOnlineMissRead.delivered s.base.1 a r.1)).map
        (fun z => (z.1,z.2,r.2))
    have same := congrArg (fun p => PMF.bind p cont) (read_shift g n q s a h)
    simpa [pulse,call,freshState,h,cont,PMF.map_comp,PMF.map_bind,PMF.bind_map,Function.comp_def] using same

theorem plain (g : Scheme) (T n : ℕ) (C : Context g T n) (pf : Partner) (ideal : Bool)
    (q : Fin 7 × W) (s : AKETicketGuard.Full g) :
    (pulse g T n C pf ideal q s).map (fun z => (z.1,z.2.1))=
      deliver (driver g T n C) pf (uniformWord g.keyLen) static ideal q s := by
  have h := AKEOnlineForgeryMonitor.step g T n C pf ideal q (freshState s)
  simp only [AKEOnlineForgeryMonitor.project,freshState] at h
  rw [OracleComp.withBadFlag_false] at h
  have hh := congrArg (PMF.map (Prod.map id Prod.fst)) h
  rw [AKETicketGuard.erase] at hh
  simpa [pulse,PMF.map_comp,Function.comp_def,AKEOnlineForgeryMonitor.project,freshState,Prod.map] using hh

noncomputable def single (g : Scheme) (T n : ℕ) (C : Context g T n) (pf : Partner) (ideal : Bool)
    (j : Fin (T+1)) (q : Fin 7 × W) (s : AKETicketGuard.Full g × Bool) :=
  if rank T n q s.1=j then OracleComp.withBadFlag (pulse g T n C pf ideal) q s
  else (deliver (driver g T n C) pf (uniformWord g.keyLen) static ideal q s.1).map (fun z => (z.1,z.2,s.2))

noncomputable def all (g : Scheme) (T n : ℕ) (C : Context g T n) (pf : Partner) (ideal : Bool)
    (q : Fin 7 × W) (s : AKETicketGuard.Full g × Finset (Fin (T+1))) :=
  (pulse g T n C pf ideal q s.1).map (fun z =>
    (z.1,z.2.1,if z.2.2 then insert (rank T n q s.1) s.2 else s.2))

theorem one_projection (g : Scheme) (T n : ℕ) (C : Context g T n) (pf : Partner) (ideal : Bool)
    (j : Fin (T+1)) (q : Fin 7 × W) (s : AKETicketGuard.Full g × Finset (Fin (T+1))) :
    single g T n C pf ideal j q (s.1,decide (j∈s.2))=
      (all g T n C pf ideal q s).map (fun z => (z.1,z.2.1,decide (j∈z.2.2))) := by
  by_cases hit : rank T n q s.1=j
  · simp only [single,all,hit,ite_true,OracleComp.withBadFlag,PMF.map_comp,Function.comp_def]
    congr 1;funext r
    cases e : r.2.2 <;> simp [e,Prod.map]
  · simp only [single,all,hit,ite_false,PMF.map_comp,Function.comp_def]
    rw [←plain g T n C pf ideal q s.1,PMF.map_comp]
    congr 1;funext r
    cases e : r.2.2 <;> simp [e,Function.comp_def,Ne.symm hit]

noncomputable def attempt (g : Scheme) (n : ℕ) (A : Machine 7) (C : Context g A.time n) (pf : Partner)
    (ideal : Bool) (j : Fin (A.time+1)) (params : W) :=
  A.runWith (single g A.time n C pf ideal j) (encodeTuple [params,[]]) ((({},empty g),[]),false)

theorem loss (g : Scheme) (n : ℕ) (A : Machine 7) (C : Context g A.time n) (pf : Partner)
    (ideal : Bool) (params : W) :
    prob (AKETicketGuard.monitor g n A C pf ideal false params) (fun r => r.2.2=true) ≤
      ∑ j : Fin (A.time+1),prob (attempt g n A C pf ideal j params) (fun r => r.2.2=true) := by
  let T := A.time
  let s : AKETicketGuard.Full g := (({},empty g),[])
  let w := encodeTuple [params,[]]
  let P := A.machine.runOracle A.time w
  let H := all g A.time n C pf ideal
  let G := OracleComp.withBadFlag (pulse g A.time n C pf ideal)
  let X := A.runWith H w (s,∅)
  have glob := Relay.runWith_stateMap (call g A.time n C pf ideal) G (fun st => (st.base,st.accepted))
    (fun q st => (shift g A.time n C pf ideal q st).symm) P (freshState s)
  have lift (q : Fin 7 × W) (r : AKETicketGuard.Full g × Finset (Fin (A.time+1))) :
      G q (r.1,decide r.2.Nonempty)=(H q r).map (fun z => (z.1,z.2.1,decide z.2.2.Nonempty)) := by
    simp only [G,H,all,OracleComp.withBadFlag,PMF.map_comp,Function.comp_def]
    congr 1;funext z
    cases e : z.2.2 <;> simp [e,Prod.map]
  have same := Relay.runWith_stateMap H G (fun st => (st.1,decide st.2.Nonempty)) lift P (s,∅)
  have non : decide (∅ : Finset (Fin (T+1))).Nonempty=false := by simp
  have both : (AKEOnlineForgeryMonitor.experiment g n A C pf ideal params).map (fun z => (z.1,z.2.base,z.2.accepted))=
      X.map (fun z => (z.1,z.2.1,decide z.2.2.Nonempty)) := by
    change A.runWith G w (s,false)=_ at glob
    change A.runWith G w (s,decide (∅ : Finset (Fin (T+1))).Nonempty)=_ at same
    rw [non] at same
    exact glob.symm.trans same
  have one (j : Fin (T+1)) : attempt g n A C pf ideal j params=
      X.map (fun z => (z.1,z.2.1,decide (j∈z.2.2))) := by
    have h := Relay.runWith_stateMap H (single g A.time n C pf ideal j) (fun st => (st.1,decide (j∈st.2)))
      (one_projection g A.time n C pf ideal j) P (s,∅)
    simpa [attempt,X,P,w,Machine.runWith,s] using h
  apply (AKEOnlineAdaptiveForgery.accepts g n A C pf ideal params).trans
  have f := congrArg (fun p : PMF (W × AKETicketGuard.Full g × Bool) =>
    p.toOuterMeasure {r | r.2.2=true}) both
  simp only [PMF.toOuterMeasure_map_apply,Set.preimage_setOf_eq,decide_eq_true_eq] at f
  unfold prob
  rw [f]
  simp_rw [one,PMF.toOuterMeasure_map_apply]
  let E := fun j : Fin (T+1) => {r : W × AKETicketGuard.Full g × Finset (Fin (T+1)) | j∈r.2.2}
  have cover : {r : W × AKETicketGuard.Full g × Finset (Fin (T+1)) | r.2.2.Nonempty} = ⋃ j,E j := by
    ext r;simp [E,Finset.Nonempty]
  simp only [Set.preimage_setOf_eq,decide_eq_true_eq]
  rw [cover]
  apply (ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr (fun i _ => Probability.PMF.toOuterMeasure_ne_top _ _))
    (MeasureTheory.measure_iUnion_fintype_le X.toOuterMeasure E)).trans_eq
  exact ENNReal.toReal_sum (fun _ _ => Probability.PMF.toOuterMeasure_ne_top _ _)
noncomputable def verifierLoss (g : Scheme) (n : ℕ) (A : Machine 7) (C : Context g A.time n) (pf : Partner)
    (ideal : Bool) (params : W) :=
  ∑ j : Fin (A.time+1),prob (attempt g n A C pf ideal j params) (fun r => r.2.2=true)

theorem protocol (g : Scheme) (n : ℕ) (A : Machine 7) (C : Context g A.time n) (pf : Partner) (params : W) :
    advantage (AKEOnlineDriver.driver g n) pf (uniformWord g.keyLen) static A params ≤
      verifierLoss g n A C pf false params + AKEOnlinePortHybrid.hops g n A pf false params +
      advantage (AKEOnlineCipherHybrid.machine g A.time n true true) pf (uniformWord g.keyLen) static A params +
      AKEOnlinePortHybrid.hops g n A pf true params + verifierLoss g n A C pf true params := by
  have h := AKEOnlinePortHybrid.game_loss g n A C pf params
  have left : AKEOnlinePortHybrid.miss g n A C pf false params ≤ verifierLoss g n A C pf false params := loss ..
  have right : AKEOnlinePortHybrid.miss g n A C pf true params ≤ verifierLoss g n A C pf true params := loss ..
  linarith

end Foundations.AKEOnlineVerificationSlots
