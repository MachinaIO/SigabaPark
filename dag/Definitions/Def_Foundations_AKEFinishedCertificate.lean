import Definitions.Def_Foundations_AKECertificateStop

/-! # Certificate validation on every AKE1 session completion
A finishing delivery in either role identifies a concrete certificate in its
incoming bytes. The actual deterministic CA verifier accepts it. In particular
a fresh payload at a completing query raises the extraction monitor.
-/
namespace Foundations.AKEFinishedCertificate
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOneFlows AKEOneSessions AKEIncomingCertificates
open AKEClockDomains AKECertificateStop

private theorem fixed (g : Config) (pk : W) (c : Cert) (h : [true]∈(check g pk c).support) :
    check g pk c=PMF.pure [true] := by
  obtain ⟨w,hw⟩ := ElGamalM.run_pure_of_det (g.CA.machine Signature.Alg.verify) (g.CA.deterministic _ rfl)
    (encodeTuple [Signature.paramsWord g.a,pk,payload c.owner,c.stamp])
  unfold check Signature.verify at h ⊢
  rw [Glue.out1_eq_map _ _ rfl,hw,PMF.pure_map] at h ⊢
  simp only [PMF.mem_support_pure_iff] at h
  rw [←h]

private theorem response (g : Config) (pk sk nonce : W) (u v : Cert) (r : Reply) (peer k : W)
    (ok : some (r,peer,k)∈(respond g pk sk nonce u v).support) : check g pk v=PMF.pure [true] := by
  obtain ⟨w,hw,rest⟩ := (PMF.mem_support_bind_iff ..).mp ok
  by_cases accepted : w=[true]
  · exact fixed _ _ _ (accepted ▸ hw)
  · simp [accepted] at rest

private theorem acceptance (g : Config) (pk sk nonce id peer k : W) (r : Reply)
    (ok : some (peer,k)∈(accept g pk sk nonce id r).support) : check g pk r.cert=PMF.pure [true] := by
  obtain ⟨w,hw,rest⟩ := (PMF.mem_support_bind_iff ..).mp ok
  by_cases accepted : w=[true]
  · exact fixed _ _ _ (accepted ▸ hw)
  · simp [accepted] at rest

theorem delivery (g : Config) (n : ℕ) (s : State) (i : ℕ) (st : Instance) (msg : W)
    (r : Event × State) (hr : r∈(deliverTo g n s i st msg).support) (done_ : r.1.finished.isSome=true) :
    ∃ c, parsed st.right msg=some c ∧ check g s.authority.1 c=PMF.pure [true] := by
  unfold deliverTo at hr
  split at hr
  · simp [rejected] at hr;subst r;contradiction
  split at hr
  next right =>
    split at hr
    · simp [stop] at hr;subst r;contradiction
    next f h =>
      split at hr
      · simp [stop] at hr;subst r;contradiction
      obtain ⟨ans,ha,hr⟩ := (PMF.mem_support_bind_iff ..).mp hr
      cases ans with
      | none => simp [stop] at hr;subst r;contradiction
      | some tuple =>
        obtain ⟨reply,peer,k⟩ := tuple
        exact ⟨f.cert,by simp [parsed,right,h],response _ _ _ _ _ _ _ _ _ ha⟩
  next notRight =>
    split at hr
    · obtain ⟨_,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
      contradiction
    next f _ =>
      split at hr
      · simp [stop] at hr;subst r;contradiction
      next rep h =>
        obtain ⟨ans,ha,hr⟩ := (PMF.mem_support_bind_iff ..).mp hr
        cases ans with
        | none => simp [stop] at hr;subst r;contradiction
        | some tuple =>
          obtain ⟨peer,k⟩ := tuple
          exact ⟨rep.cert,by simp [parsed,notRight,h],acceptance _ _ _ _ _ _ _ _ ha⟩

end Foundations.AKEFinishedCertificate
