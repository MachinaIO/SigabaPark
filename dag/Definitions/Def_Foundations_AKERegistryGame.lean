import Definitions.Def_Foundations_AKERegistryOrigin
import Definitions.Def_Foundations_AKECAExtraction

/-! # Certificate origin after adaptive scheduling in either AKE1 experiment
The monitor may continue the run or stop at its first valid fresh certificate.
Every supported final state in either variant retains the exact registered
owner of each issued payload with an honest identity.
-/
namespace Foundations.AKERegistryGame
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOneFlows AKEOneSessions AKECAOracle AKECAInteraction
open AKECertificateStop AKERegistryOrigin AKECAExtraction

private theorem routing (g : Config) (n : ℕ) (pk ask : W) (pf : Partner) (ideal : Bool)
    (q : Fin 7 × W) (s : Base) (h : Sound s.1) (r : W × Base)
    (hr : r∈(route g n pk (Signature.signOracle g.a g.CA none ask) pf ideal q s).support) : Sound r.2.1 := by
  let d := external g n pk (Signature.signOracle g.a g.CA none ask)
  have seen : r.2.1∈((deliver d pf (uniformWord g.keyLen) static ideal q s).map (fun z => z.2.1)).support :=
    (PMF.mem_support_map_iff ..).mpr ⟨r,hr,rfl⟩
  rw [observation] at seen
  obtain ⟨v,hv,eq⟩ := (PMF.mem_support_map_iff ..).mp seen
  exact eq ▸ step_sound g n pk ask q s.1 h v hv

theorem adaptive (g : Config) (n : ℕ) (pk ask : W) (pf : Partner) (ideal stopped : Bool)
    (A : Machine 7) (input : W) (r : W × Monitor)
    (hr : r∈(A.runWith (handler g n pk (Signature.signOracle g.a g.CA none ask) pf ideal stopped)
      input (start pk,none)).support) : Sound r.2.1.1 := by
  apply ProbOracleComp.runWith_invariant _ (fun m : Monitor => Sound m.1.1) _ (A.machine.runOracle A.time input)
    (start pk,none) _ r.1 r.2 hr
  · intro q st h w t ht
    simp only [handler] at ht
    split at ht
    · simp only [PMF.mem_support_pure_iff] at ht
      exact (Prod.mk.inj ht).2 ▸ h
    · obtain ⟨v,hv,eq⟩ := (PMF.mem_support_map_iff ..).mp ht
      exact (Prod.mk.inj eq).2 ▸ routing g n pk ask pf ideal q st.1 h v hv
  · constructor <;> simp [start,ids]

theorem honest_owner (h : Host) (ok : Sound h) (c : Cert) (who : User)
    (registered : who∈h.1.users) (identity : who.cert.owner.id=c.owner.id)
    (issued : payload c.owner∈h.2.map Prod.fst) : c.owner=who.cert.owner := by
  have mem : who.cert.owner.id∈ids h.1 := List.mem_map.mpr ⟨who,registered,rfl⟩
  rcases ok.origin c.owner issued with corrupt|⟨other,hm,owner⟩
  · exact False.elim (ok.separate _ mem (identity ▸ corrupt))
  · have same : other=who := List.inj_on_of_nodup_map ok.unique hm registered
      ((congrArg Public.id owner).trans identity.symm)
    exact owner ▸ congrArg (fun u : User => u.cert.owner) same

end Foundations.AKERegistryGame
