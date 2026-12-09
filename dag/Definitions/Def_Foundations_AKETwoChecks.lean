import Definitions.Def_Foundations_AKETwoSessions

/-! # Both authenticators on successful AKE2 delivery
Every completed AKE2 delivery identifies an actual peer certificate and user
signature in the received bytes. Both deterministic public verifiers accept.
The first-role and second-role signature messages occupy disjoint canonical
encodings, including for adversarial public keys and ciphertexts.
-/
namespace Foundations.AKETwoChecks
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOneFlows AKETwoExchange AKETwoSessions

structure Evidence where
  owner : AKETwoExchange.User
  msg : W
  tag : W

def candidate (st : Instance) (w : W) : Option Evidence := do
  if st.right then
    let f ← readFirst w
    return ⟨f.owner,initial f.pk,f.signature⟩
  else
    let (f,_) ← st.pending
    let r ← readSecond w
    return ⟨r.owner,signed f.pk r.cipher f.owner.id,r.signature⟩

def Valid (g : Config) (pk : W) (v : Evidence) :=
  certified g pk v.owner=PMF.pure [true] ∧
  Signature.verify g.s g.S v.owner.vk v.msg v.tag=PMF.pure [true]

private theorem fixed (p : Signature.Params) (I : Impl Signature.sig) (pk m z : W)
    (ok : [true]∈(Signature.verify p I pk m z).support) : Signature.verify p I pk m z=PMF.pure [true] := by
  obtain ⟨w,hw⟩ := ElGamalM.run_pure_of_det (I.machine Signature.Alg.verify) (I.deterministic _ rfl)
    (encodeTuple [Signature.paramsWord p,pk,m,z])
  unfold Signature.verify at ok ⊢
  rw [Glue.out1_eq_map _ _ rfl,hw,PMF.pure_map] at ok ⊢
  rw [PMF.mem_support_pure_iff] at ok
  rw [←ok]

theorem right (g : Config) (pk sk : W) (u : AKETwoExchange.User) (f : AKETwoExchange.First)
    (r : Second) (peer k : W) (h : some (r,peer,k)∈(answer g pk u sk f).support) :
    Valid g pk ⟨f.owner,initial f.pk,f.signature⟩ := by
  obtain ⟨a,ha,rest⟩ := (PMF.mem_support_bind_iff ..).mp h
  by_cases ca : a=[true]
  · simp only [ca,ite_true] at rest
    obtain ⟨b,hb,done_⟩ := (PMF.mem_support_bind_iff ..).mp rest
    by_cases usr : b=[true]
    · exact ⟨fixed _ _ _ _ _ (ca ▸ ha),fixed _ _ _ _ _ (usr ▸ hb)⟩
    · simp [usr] at done_
  · simp [ca] at rest

theorem left (g : Config) (pk sk : W) (f : AKETwoExchange.First) (r : Second) (peer k : W)
    (h : some (peer,k)∈(finish g pk sk f r).support) :
    Valid g pk ⟨r.owner,signed f.pk r.cipher f.owner.id,r.signature⟩ := by
  obtain ⟨a,ha,rest⟩ := (PMF.mem_support_bind_iff ..).mp h
  by_cases ca : a=[true]
  · simp only [ca,ite_true] at rest
    obtain ⟨b,hb,done_⟩ := (PMF.mem_support_bind_iff ..).mp rest
    by_cases usr : b=[true]
    · exact ⟨fixed _ _ _ _ _ (ca ▸ ha),fixed _ _ _ _ _ (usr ▸ hb)⟩
    · simp [usr] at done_
  · simp [ca] at rest

theorem delivery (g : Config) (s : Store) (i : ℕ) (st : Instance) (w : W) (out : Event × Store)
    (h : out∈(receive g s i st w).support) (ok : out.1.finished.isSome=true) :
    ∃ e,candidate st w=some e ∧ Valid g s.authority.1 e := by
  unfold receive at h
  split at h
  · simp at h;subst out;contradiction
  split at h
  next role =>
    split at h
    · simp at h;subst out;contradiction
    next f packet =>
      obtain ⟨ans,ha,rfl⟩ := (PMF.mem_support_map_iff ..).mp h
      cases ans with
      | none => contradiction
      | some z =>
        obtain ⟨r,peer,k⟩ := z
        exact ⟨_,by simp [candidate,role,packet],right _ _ _ _ _ _ _ _ ha⟩
  next role =>
    split at h
    · obtain ⟨_,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp h
      contradiction
    next f sk pending =>
      split at h
      · simp at h;subst out;contradiction
      next r packet =>
        obtain ⟨ans,ha,rfl⟩ := (PMF.mem_support_map_iff ..).mp h
        cases ans with
        | none => contradiction
        | some z =>
          obtain ⟨peer,k⟩ := z
          exact ⟨_,by simp [candidate,role,pending,packet],left _ _ _ _ _ _ _ ha⟩

theorem domains_disjoint (x y c id : W) : initial x≠signed y c id := by
  intro h
  have eq := SigabaNeo.encodeTuple_injective h
  simp at eq

end Foundations.AKETwoChecks
