import Definitions.Def_Foundations_AKEOnlineAdaptiveEnrollment
import Definitions.Def_Foundations_AKEOnlinePublicJournal
import Definitions.Def_Foundations_AKEOnlineNonce

/-! All seven channels run against the actual recipient-indexed hybrid. Each
call reserves an independent credential word, including rejected registrations
and non-registration calls. This dominates all roster collisions while keeping
the full law of partner records, wire outputs and secret state. -/
namespace Foundations.AKEOnlineCredentialBirthday
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOnlineTickets AKEOnlineDriver
open AKEOnlineAdaptiveEnrollment AKEOnlineRecipientEnrollment

def store (s : Base) (id : W) (u : Keys) (corrupt : Bool) : W × Base :=
  let b := {s.1.1 with ticks:=s.1.1.ticks+1}
  let t := {b with registry:=(id,u)::b.registry}
  if accepts b corrupt id then
    if corrupt then (keyWord u,(trace {t with corrupt:=id::b.corrupt} (encodeTuple [unary 0,id]),s.1.2),s.2)
    else ([],({t with honest:=id::b.honest},s.1.2),s.2)
  else ([],(b,s.1.2),s.2)

def enrolled (q : Fin 7 × W) := q.1=0 ∨ q.1=1
instance (q : Fin 7 × W) : Decidable (enrolled q) := inferInstanceAs (Decidable (_ ∨ _))

theorem actual (g : Scheme) (T n stage : ℕ) (pf : Partner) (ideal : Bool) (q : Fin 7 × W)
    (s : Base) (reg : enrolled q) :
    original g T n stage pf ideal q s=(uniformWord g.cipher.keyLen).bind fun e =>
      (uniformWord g.mac.keyLen).map fun h => store s q.2 ⟨e,h⟩ (decide (q.1=1)) := by
  rcases reg with reg|reg <;>
    simp [original,deliver,AKETicketUserHybrid.driver,AKEOnlineCipherHybrid.machine,AKEOnlineCipherHybrid.missed,
      AKETicketMiss.seen,AKEOnlineCipherHybrid.raw,AKEOnlineDriver.step,reg,enroll,store,accepts,trace,
      event,PMF.map_bind,PMF.bind_map,Function.comp_def,←PMF.bind_pure_comp] <;>
    (repeat' split) <;> simp_all [PMF.bind_const] <;> grind

noncomputable def one (g : Scheme) (T n stage : ℕ) (pf : Partner) (ideal mac : Bool) (q : Fin 7 × W)
    (s : Base) (k : W) : PMF (W × Base) :=
  if enrolled q then
    if mac then (uniformWord g.mac.keyLen).map fun a => store s q.2 ⟨k,a⟩ (decide (q.1=1))
    else (uniformWord g.cipher.keyLen).map fun e => store s q.2 ⟨e,k⟩ (decide (q.1=1))
  else original g T n stage pf ideal q s

theorem draw (g : Scheme) (T n stage : ℕ) (pf : Partner) (ideal mac : Bool) (q : Fin 7 × W) (s : Base) :
    (uniformWord (width g (!mac))).bind (one g T n stage pf ideal mac q s)=original g T n stage pf ideal q s := by
  change ((uniformWord _).bind fun k => one g T n stage pf ideal mac q s k)=_
  by_cases h : enrolled q
  · rw [actual _ _ _ _ _ _ _ _ h]
    cases mac <;> simp only [one,h,ite_true,Bool.not_false,Bool.not_true,width,Bool.false_eq_true,ite_false]
    · simp only [←PMF.bind_pure_comp];exact PMF.bind_comm ..
  · simp [one,h]

structure Monitor where
  base : Base
  seen : Finset W := ∅
  bad : Bool := false

noncomputable def call (g : Scheme) (T n stage : ℕ) (pf : Partner) (ideal mac : Bool) (q : Fin 7 × W)
    (s : Monitor) := (uniformWord (width g (!mac))).bind fun k =>
  (one g T n stage pf ideal mac q s.base k).map (fun z => (z.1,(⟨z.2,insert k s.seen,s.bad || decide (k∈s.seen)⟩ : Monitor)))

theorem projection (g : Scheme) (T n stage : ℕ) (pf : Partner) (ideal mac : Bool) (A : Machine 7)
    (w : W) (s : Base) :
    (A.runWith (call g T n stage pf ideal mac) w {base:=s}).map (fun z => (z.1,z.2.base))=
      A.runWith (original g T n stage pf ideal) w s := by
  symm
  apply Relay.runWith_stateMap _ _ Monitor.base _ (A.machine.runOracle A.time w) (⟨s,∅,false⟩ : Monitor)
  intro q m
  rw [←draw g T n stage pf ideal mac q m.base,call,PMF.map_bind]
  apply congrArg
  funext k
  rw [PMF.map_comp];exact (PMF.map_id _).symm

theorem bound (g : Scheme) (T n stage : ℕ) (pf : Partner) (ideal mac : Bool) (A : Machine 7) (w : W) (s : Base) :
    (A.runWith (call g T n stage pf ideal mac) w {base:=s}).toOuterMeasure {z | z.2.bad=true} ≤
      (A.time.choose 2 : ℕ)*((1:ENNReal)/2^(width g (!mac))) := by
  let m : Monitor := {base:=s}
  let d := width g (!mac)
  suffices h : (A.runWith (call g T n stage pf ideal mac) w m).toOuterMeasure {r | r.2.bad=true} ≤
      ((A.time*m.seen.card+A.time.choose 2 : ℕ):ENNReal)*((1:ENNReal)/2^d) by simpa [m,d] using h
  apply ProbOracleComp.toOuterMeasure_bad_choose_two_le (handler:=call g T n stage pf ideal mac)
    (bad:=fun r => r.bad=true) (fun r => r.seen.card) ((1:ENNReal)/2^d) _ _
    (A.machine.query_bounds_runOracle A.time w).1 (s:=m) (by simp [m])
  · intro q v clean
    have seenLaw : ((call g T n stage pf ideal mac q v).map fun z => z.2.bad)=
        (uniformWord d).map (fun k => v.bad || decide (k∈v.seen)) := by
      simp only [call,PMF.map_bind,PMF.map_comp,Function.comp_def,d]
      simp_rw [show ∀ (μ : PMF (W × Base)) (b : Bool),μ.map (fun _ => b)=PMF.pure b from fun _ _ => PMF.map_const ..]
      exact PMF.bind_pure_comp .. 
    have eq := congrArg (fun (p : PMF Bool) => p.toOuterMeasure {true}) seenLaw
    simp only [PMF.toOuterMeasure_map_apply] at eq
    refine le_trans eq.le ?_
    simpa [Set.preimage,clean] using BitString.toOuterMeasure_uniformList_finset_le d v.seen
  · intro q v _ r hr _
    obtain ⟨k,_,hk⟩ := (PMF.mem_support_bind_iff ..).mp hr
    obtain ⟨z,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hk
    exact Finset.card_insert_le ..

end Foundations.AKEOnlineCredentialBirthday
