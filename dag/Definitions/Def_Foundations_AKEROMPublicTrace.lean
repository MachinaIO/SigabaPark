import Definitions.Def_Foundations_AKEROMTargetConfirm

/-! # Public query extraction for a programmed AKE5 or AKE6 confirmation
Exposure in the confirmation game implies that the exact target hash input
occurs in the public traffic of the clocked machine. The public list is at
most its actual clock for an empty initial public log.
-/
namespace Foundations.AKEROMPublicTrace
open SigabaNeo Cslib AKEPartner AKEConfirmation AKEROMTargetHost AKEROMTargetConfirm

theorem logged (p : ROM.Params) (x v : W) (q : Q 2) (s : History) (r : W × History)
    (h : r∈(host p x v q s).support) :
    r.2.publicLog=if q.1=0 then s.publicLog else q.2::s.publicLog := by
  unfold host at h
  split at h
  next port => simp at h;subst r;simp [port]
  next port =>
    simp only [port,ite_false]
    unfold AKEROMTargetHost.step at h
    repeat' first | split at h | (simp only [PMF.mem_support_pure_iff] at h;subst r;rfl)
    obtain ⟨w,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp h
    rfl

def consistent (x : W) (z : State History) := z.exposed=true → x∈z.base.publicLog

private theorem preserve (p : ROM.Params) (x v k : W) (q : Q 2) (z : State History) (h : consistent x z)
    (r : W × State History) (hr : r∈(AKEConfirmation.oracle (host p x v) (action p x) (some k) q z).support) :
    consistent x r.2 := by
  obtain ⟨a,ha,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
  have log := logged p x v q z.base a ha
  unfold consistent at *
  cases exp : z.exposed
  · by_cases port : q.1=0
    · simp [next,action,port,exp]
    by_cases hit : q.2=x ∧ q.2.length≤p.maxInput
    · simp [next,action,port,exp,hit,log,hit.1,(hit.1 ▸ hit.2 : x.length≤p.maxInput)]
    · simp [next,action,port,exp,hit]
  · have old := h exp
    by_cases port : q.1=0 <;> simp [next,exp,log,port,old]

theorem occurs (p : ROM.Params) (x v k : W) (A : Machine 2) (input : W) (s : History)
    (r : W × State History) (hr : r∈(A.runWith (AKEConfirmation.oracle (host p x v) (action p x) (some k))
      input {base:=s}).support) : consistent x r.2 := by
  apply ProbOracleComp.runWith_invariant _ (consistent x) _ (A.machine.runOracle A.time input) ({base:=s} : State History)
    (by simp [consistent]) r.1 r.2 hr
  intro q z good w z' hx
  exact preserve _ _ _ _ _ _ good (w,z') hx

theorem length_bound (p : ROM.Params) (x v k : W) (A : Machine 2) (input : W) (s : History)
    (r : W × State History) (hr : r∈(A.runWith (AKEConfirmation.oracle (host p x v) (action p x) (some k))
      input {base:=s}).support) : r.2.base.publicLog.length ≤ s.publicLog.length+A.time := by
  apply OracleComp.IsCostBounded.measure_le (A.machine.query_bounds_runOracle A.time input).1 _
    (fun z : State History => z.base.publicLog.length) _ hr
  intro q z out st h
  cases q with
  | inl j =>
    change (out,st)∈(StateT.lift (ProbComp.unifOracle j) z).support at h
    simp only [StateT.lift,Probability.PMF.monad_bind_eq_bind,Probability.PMF.monad_pure_eq_pure,
      PMF.mem_support_bind_iff,PMF.mem_support_pure_iff,Prod.mk.injEq] at h
    obtain ⟨_,_,_,rfl⟩ := h
    simp
  | inr q =>
    obtain ⟨a,ha,eq⟩ := (PMF.mem_support_map_iff ..).mp h
    have stEq : (next (action p x q z.base) (some k) z a).2=st := congrArg Prod.snd eq
    rw [←stEq]
    have log := logged p x v q z.base a ha
    cases exp : z.exposed <;> cases act : action p x q z.base <;> by_cases port : q.1=0 <;> simp [next,exp,act,log,port]

end Foundations.AKEROMPublicTrace
