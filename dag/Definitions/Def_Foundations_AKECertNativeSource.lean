import Definitions.Def_Foundations_AKECertRelayBounds
import Definitions.Def_Foundations_AKERegistrationDomains

/-! # Native realization of the registration certificate subprogram
The private and challenger journals may start with different histories.
The routine implements the two-channel source program on every admissible
payload, with both chronological updates visible in the output law.
-/
namespace Foundations.AKECertNativeSource
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open AKEPartner AKEOneSessions AKEOneFlows AKECAOracle AKECertJournalPort AKECertRelayBounds

def layout (u : Public) (r : (Cert × Journal) × Journal) :=
  (Inline.layout (m:=3) (payload u) (certWord r.1.1) (journal r.1.2),r.2)

theorem compile (g : Config) (pk sk : W) (Q L T : ℕ) (u : Public) (j : Journal)
    (width : (payload u).length≤Q) (timeEq : L=(g.CA.machine Signature.Alg.sign).time)
    (count : j.length≤T) (bounds : ∀ r∈j,r.1.length≤Q ∧ r.2.length≤L)
    (domain : Signature.IsMsg g.a (payload u)) :
    Relay.FwdRuns (AKENativeCA.ports g pk sk)
      (AKECertSigningRelay.routine 0 Q L (T*rowSpace Q L))
      (Inline.layout (m:=3) (payload u) [] (journal j))
      (fun remote => (ProbOracleComp.runWith (AKENativeCA.ports g pk sk)
        (AKECAAdaptivePorts.signOnly (AKECAProgram.certify g u j)) remote).map (layout u)) := by
  subst L
  have space := (journal_space _ _ j bounds).trans (Nat.mul_le_mul_right _ count)
  convert AKECertSigningRelay.registration g pk sk Q _ u j width space domain using 1
  funext remote
  rw [AKECAAdaptivePorts.signOnly_run]
  simp [AKECAProgram.certify,ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query,
    ProbOracleComp.runWith_pure,Signature.signOracle,domain,PMF.bind_map,PMF.map_comp,
    layout,Function.comp_def,PMF.bind_pure_comp]

end Foundations.AKECertNativeSource
