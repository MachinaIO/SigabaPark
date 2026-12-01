import Definitions.Def_Foundations_AKECAOracle

/-! # Removing the CA signing key from AKE1 session processing
Opening and delivering to sessions use only the CA verification key. Erasing
the signing key commutes with every nonregistration query, including invalid
session indices, aborted handshakes and both successful completion paths.
-/
namespace Foundations.AKECAPublicSteps
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOneFlows AKEOneSessions AKECAOracle

def setKey (k : W) (s : State) := {s with authority:=(s.authority.1,k)}

def project (k : W) (r : Event × State) := (r.1,setKey k r.2)

private theorem opened (k : W) (q : W) (s : State) :
    (openSession q s).map (project k)=openSession q (setKey k s) := by
  simp only [openSession,setKey]
  repeat' first | split | rfl | simp only [rejected,PMF.pure_map]

private theorem delivered (k : W) (g : Config) (n : ℕ) (s : State) (i : ℕ) (st : Instance) (msg : W) :
    (deliverTo g n s i st msg).map (project k)=deliverTo g n (setKey k s) i st msg := by
  unfold deliverTo
  repeat' first | split | rfl | simp only [PMF.map_bind,PMF.map_comp,rejected,stop,PMF.pure_map]
  all_goals apply Probability.PMF.bind_congr_on_support <;> intro ans _
  all_goals cases ans <;> simp only [PMF.pure_map] <;> rfl

theorem session_step (k : W) (g : Config) (n : ℕ) (q : Fin 7 × W) (s : State)
    (h₀ : q.1≠0) (h₁ : q.1≠1) :
    (step g n q s).map (project k)=step g n q (setKey k s) := by
  simp only [step,setKey,h₀,h₁,ite_false]
  repeat' first | apply opened | apply delivered | rfl | split | simp only [rejected,PMF.pure_map]

end Foundations.AKECAPublicSteps
