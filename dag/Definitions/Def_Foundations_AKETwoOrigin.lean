import Definitions.Def_Foundations_AKETwoChecks

/-! # Ordinary signature origin implies loose first and second AKE2 flow matches
A journal entry names the signer, sending instance and public flow. Matching
the accepted message to the signer's earlier submitted payload determines
the role and all signed fields, without requiring identical signature bytes.
-/
namespace Foundations.AKETwoOrigin
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOneFlows AKETwoExchange AKETwoSessions AKETwoChecks

inductive Emission where
  | first (sid : ℕ) (f : AKETwoExchange.First)
  | second (sid : ℕ) (f : AKETwoExchange.First) (r : Second)

def owner : Emission → AKETwoExchange.User
  | .first _ f => f.owner
  | .second _ _ r => r.owner

def payload : Emission → W
  | .first _ f => initial f.pk
  | .second _ f r => signed f.pk r.cipher f.owner.id

def claims (log : List Emission) (id vk : W) :=
  (log.filter (fun e => (owner e).id==id && (owner e).vk==vk)).map payload

theorem first_origin (log : List Emission) (f : AKETwoExchange.First)
    (used : initial f.pk∈claims log f.owner.id f.owner.vk) :
    ∃ i prev,Emission.first i prev∈log ∧ prev.pk=f.pk ∧ prev.owner.id=f.owner.id ∧ prev.owner.vk=f.owner.vk := by
  obtain ⟨e,mem,msg⟩ := List.mem_map.mp used
  obtain ⟨prior,who⟩ := List.mem_filter.mp mem
  cases e with
  | first i prev =>
    have fields := SigabaNeo.encodeTuple_injective msg
    simp [owner] at who
    exact ⟨i,prev,prior,(List.cons.inj fields).1,who⟩
  | second i a b => exact False.elim (domains_disjoint _ _ _ _ msg.symm)

theorem second_origin (log : List Emission) (f : AKETwoExchange.First) (r : Second)
    (used : signed f.pk r.cipher f.owner.id∈claims log r.owner.id r.owner.vk) :
    ∃ i a b,Emission.second i a b∈log ∧ a.pk=f.pk ∧ b.cipher=r.cipher ∧ a.owner.id=f.owner.id ∧
      b.owner.id=r.owner.id ∧ b.owner.vk=r.owner.vk := by
  obtain ⟨e,mem,msg⟩ := List.mem_map.mp used
  obtain ⟨prior,who⟩ := List.mem_filter.mp mem
  cases e with
  | first i prev => exact False.elim (domains_disjoint _ _ _ _ msg)
  | second i a b =>
    have fields := SigabaNeo.encodeTuple_injective msg
    change [a.pk,b.cipher,a.owner.id]=[f.pk,r.cipher,f.owner.id] at fields
    simp only [List.cons.injEq,and_true] at fields
    simp [owner] at who
    exact ⟨i,a,b,prior,fields.1,fields.2.1,fields.2.2,who⟩

end Foundations.AKETwoOrigin
