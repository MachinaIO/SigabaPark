import Definitions.Def_Foundations_AKEIncomingCertificates
import CslibFrontier.Languages.Probabilistic.UntilBad.Flag

/-! # Stopping AKE1 at its first fresh valid CA certificate
The observing game keeps delivering and signing after the first such query.
The stopped game instead preserves the candidate and the current signing
journal before answering that delivery. Both games have the same probability
of encountering the event for every adaptive adversary in either key experiment.
-/
namespace Foundations.AKECertificateStop
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOneFlows AKEOneSessions AKECAOracle AKECAInteraction
open AKEIncomingCertificates AKEClockDomains

abbrev Base := Host × List Record
abbrev Monitor := Base × Option Cert

def Valid (g : Config) (pk : W) (log : Journal) (c : Cert) :=
  Signature.IsMsg g.a (payload c.owner) ∧ payload c.owner∉log.map Prod.fst ∧
  check g pk c=PMF.pure [true]

noncomputable def detect (g : Config) (pk : W) (q : Fin 7 × W) (b : Base) : Option Cert := by
  classical exact (incoming q b.1.1).filter (fun c => decide (Valid g pk b.1.2 c))

def bad (s : Monitor) := s.2.isSome=true

noncomputable def route (g : Config) (n : ℕ) (pk : W) (O : Oracle) (pf : Partner) (ideal : Bool) :=
  deliver (external g n pk O) pf (uniformWord g.keyLen) static ideal

noncomputable def handler (g : Config) (n : ℕ) (pk : W) (O : Oracle) (pf : Partner) (ideal stopped : Bool)
    (q : Fin 7 × W) (s : Monitor) : PMF (W × Monitor) :=
  let mark := s.2.orElse fun _ => detect g pk q s.1
  if stopped && mark.isSome then PMF.pure ([],(s.1,mark)) else
    (route g n pk O pf ideal q s.1).map (fun r => (r.1,(r.2,mark)))

theorem erase (g : Config) (n : ℕ) (pk : W) (O : Oracle) (pf : Partner) (ideal : Bool)
    (A : Machine 7) (input : W) (s : Base) :
    A.runWith (route g n pk O pf ideal) input s=
      (A.runWith (handler g n pk O pf ideal false) input (s,none)).map (fun z => (z.1,z.2.1)) := by
  apply Relay.runWith_stateMap _ _ Prod.fst _ (A.machine.runOracle A.time input) (s,none)
  intro q st
  simp only [handler,Bool.false_and,Bool.false_eq_true,ite_false,PMF.map_comp]
  exact (PMF.map_id _).symm

theorem stopping (g : Config) (n : ℕ) (pk : W) (O : Oracle) (pf : Partner) (ideal : Bool)
    (A : Machine 7) (input : W) (s : Base) :
    (A.runWith (handler g n pk O pf ideal false) input (s,none)).toOuterMeasure {r | bad r.2}=
    (A.runWith (handler g n pk O pf ideal true) input (s,none)).toOuterMeasure {r | bad r.2} := by
  have law : OracleComp.IdenticalUntilBad (handler g n pk O pf ideal false) (handler g n pk O pf ideal true) bad := by
    constructor
    · intro q st clean a next good
      cases hm : st.2 with
      | some c => simp [bad,hm] at clean
      | none =>
        cases h : detect g pk q st.1 with
        | none => simp [handler,hm,h]
        | some c =>
          have no : next.2=none := by cases k : next.2 <;> simp_all [bad]
          simp [handler,hm,h,PMF.map_apply,PMF.pure_apply,no,Prod.ext_iff]
    · intro q st known r hr
      cases hm : st.2 with
      | none => simp [bad,hm] at known
      | some c =>
        simp only [handler,hm,Option.orElse_some,Bool.false_and,Bool.false_eq_true,ite_false,PMF.mem_support_map_iff] at hr
        obtain ⟨_,_,rfl⟩ := hr
        rfl
    · intro q st known r hr
      cases hm : st.2 with
      | none => simp [bad,hm] at known
      | some c => simp [handler,hm] at hr;subst r;rfl
  exact law.probOracleComp.bad_eq (A.machine.runOracle A.time input) (s,none)

theorem detected (g : Config) (A : Machine 7) (cover : Covers g.a.msgLens (certBound g A.time))
    (pk : W) (q : Fin 7 × W) (b : Base) (c : Cert) (width : q.2.length≤A.time)
    (found : incoming q b.1.1=some c) :
    detect g pk q b=some c ↔ payload c.owner∉b.1.2.map Prod.fst ∧ check g pk c=PMF.pure [true] := by
  classical
  simp [detect,found,Option.filter,Valid,domain g A cover q b.1.1 c width found]

end Foundations.AKECertificateStop
