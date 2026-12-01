import Definitions.Def_Foundations_AKECertificateStop

/-! # The AKE1 fresh-CA event at the signature challenger's terminal check
When the stopped host outputs its saved certificate, the signer's journal at
termination is exactly the one from the first detection. Running the actual
public verifier and the ordinary message-freshness predicate of Game 13.1
wins with exactly the probability of that event in the observing experiment.
-/
namespace Foundations.AKECATerminal
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOneFlows AKEOneSessions AKECAOracle AKECAInteraction
open AKECertificateStop

local instance (s : Monitor) : Decidable (bad s) := inferInstanceAs (Decidable (s.2.isSome=true))

def invariant (g : Config) (pk : W) (s : Monitor) :=
  ∀ c, s.2=some c → Valid g pk s.1.1.2 c

private theorem preserve (g : Config) (n : ℕ) (pk : W) (O : Oracle) (pf : Partner) (ideal : Bool)
    (q : Fin 7 × W) (s : Monitor) (prior : invariant g pk s) (v : W) (t : Monitor)
    (h : (v,t)∈(handler g n pk O pf ideal true q s).support) : invariant g pk t := by
  classical
  cases hm : s.2 with
  | some c =>
    simp [handler,hm] at h
    obtain ⟨_,rfl⟩ := h
    intro x hx
    cases hx
    exact prior _ hm
  | none =>
    cases hit : detect g pk q s.1 with
    | some c =>
      simp [handler,hm,hit] at h
      obtain ⟨_,rfl⟩ := h
      intro x hx;cases hx
      have ok := (Option.filter_eq_some_iff.mp hit).2
      exact of_decide_eq_true ok
    | none =>
      simp [handler,hm,hit,PMF.mem_support_map_iff] at h
      obtain ⟨_,_,hr⟩ := h
      intro c hc
      grind

def submission (s : Monitor) : W × Journal :=
  (match s.2 with | none => [] | some c => encodeTuple [payload c.owner,c.stamp],s.1.1.2)

noncomputable def terminal (g : Config) (pk : W) (r : W × Journal) : PMF Signature.Outcome :=
  match decodeArgs 2 r.1 with
  | some [m,v] => (Signature.verify g.a g.CA pk m v).map (fun w => (some (m,v),r.2,w))
  | _ => PMF.pure (none,r.2,[])

private theorem empty : decodeArgs 2 []=none := by
  unfold decodeArgs
  split
  next h =>
    obtain ⟨xs,hlen,eq⟩ := h
    cases xs with
    | nil => simp at hlen
    | cons a as => simp [SigabaNeo.Tape.Prog.encodeTuple_cons] at eq
  next => rfl

theorem adjudicate (g : Config) (pk : W) (s : Monitor) (valid : invariant g pk s) :
    (terminal g pk (submission s)).toOuterMeasure {o | Signature.Wins g.a o}=
      if bad s then 1 else 0 := by
  classical
  cases hm : s.2 with
  | none => simp [submission,hm,terminal,empty,Signature.Wins,bad,PMF.toOuterMeasure_pure_apply]
  | some c =>
    obtain ⟨legal,fresh,verified⟩ := valid c hm
    have e : decodeArgs 2 (encodeTuple [payload c.owner,c.stamp])=some [payload c.owner,c.stamp] :=
      CPACipher.decodeArgs_encodeTuple [payload c.owner,c.stamp]
    change Signature.verify g.a g.CA pk (payload c.owner) c.stamp=PMF.pure [true] at verified
    simp at fresh
    simp [submission,hm,terminal,e,verified,Signature.Wins,legal,fresh,bad,PMF.toOuterMeasure_pure_apply]

theorem probability (g : Config) (n : ℕ) (pk : W) (O : Oracle) (pf : Partner) (ideal : Bool)
    (A : Machine 7) (input : W) (s : Base) :
    (A.runWith (handler g n pk O pf ideal false) input (s,none)).toOuterMeasure {r | bad r.2} =
      ((A.runWith (handler g n pk O pf ideal true) input (s,none)).bind
        (fun r => terminal g pk (submission r.2))).toOuterMeasure {o | Signature.Wins g.a o} := by
  classical
  rw [stopping,PMF.toOuterMeasure_bind_apply,PMF.toOuterMeasure_apply]
  apply tsum_congr
  intro r
  by_cases hr : r∈(A.runWith (handler g n pk O pf ideal true) input (s,none)).support
  · have valid := ProbOracleComp.runWith_invariant (handler g n pk O pf ideal true) (invariant g pk)
      (preserve g n pk O pf ideal) (A.machine.runOracle A.time input) (s,none) (by intro c h;contradiction) r.1 r.2 hr
    rw [adjudicate g pk r.2 valid]
    by_cases hit : bad r.2 <;> simp [Set.indicator_apply,hit]
  · simp [(PMF.apply_eq_zero_iff ..).2 hr,Set.indicator_apply]

end Foundations.AKECATerminal
