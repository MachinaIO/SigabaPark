import Definitions.Def_Foundations_AKEOnlineClientGame

/-! The recipient CPA client simulates a presampled secret at its chosen
registration without receiving that secret. -/
namespace Foundations.AKEOnlinePresampledClient
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOnlineTickets AKEOnlineDriver AKEOnlineCipherHybrid
open AKEOnlineBlindEnrollment AKEOnlineBlindDelivery AKEOnlineRecipientEnrollment AKEOnlinePortHybrid
open AKEOnlineClientGame AKEOnlinePublicJournal
open AKEOnlineAdaptiveEnrollment hiding selected

theorem allocation (g : Scheme) (T n j : ℕ) (hj : j≤T) (s : Base) (q : Fin 7 × W)
    (valid : active j q s=true) (k : W) (len : k.length=g.cipher.keyLen) (O : AKETicketCPA.LR)
    (pf : Partner) (ideal : Bool) :
    (AKEOnlineAdaptiveEnrollment.selected g false s q.2 k).map (AKEOnlineClientGame.project T j)=
      deliver (AKEOnlineCPAClient.driver g T n j O) pf (uniformWord g.keyLen) static ideal q (AKEOnlineClientGame.erase T j s) := by
  obtain ⟨op,selected⟩ : q.1=0 ∧ use j s.1.1 false q.2=true := by simpa [active] using valid
  have hon : q.2∉s.1.1.honest := by simp [use,accepts] at selected;tauto
  have ix : s.1.1.honest.length=j := by simp [use] at selected;tauto
  have acc : accepts s.1.1 false q.2=true := by simp [use] at selected;tauto
  let t := tick s.1.1
  have go : use j (tick (snapshot T j s.1.1)) false q.2=true := selected
  have allowed : accepts (tick (snapshot T j s.1.1)) false q.2=true := acc
  simp only [deliver,AKEOnlineCPAClient.driver,AKEOnlineCPAClient.handler,op,
    show (0:Fin 7)≠3 by decide,show (0:Fin 7)≠4 by decide,show (0:Fin 7)≠1 by decide,
    ite_false,ite_true,true_or,decide_false,PMF.bind_map,AKEOnlineClientGame.erase,AKEOnlineCPAClient.expose,
    enrollPublic,go,allowed,AKEOnlineAdaptiveEnrollment.selected,Bool.false_eq_true,PMF.map_comp,Function.comp_apply]
  rw [←PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro a _
  have eq := (hidden T j t q.2 k (List.replicate g.cipher.keyLen false) a hon ix hj (by simp [len])).trans
    (projected T j t false q.2 ⟨List.replicate g.cipher.keyLen false,a⟩).symm
  exact congrArg (fun r : Event × Store => PMF.pure (r.1.output,(r.2,redact false s.1.2),s.2)) eq

end Foundations.AKEOnlinePresampledClient
