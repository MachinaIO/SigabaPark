import Definitions.Def_Foundations_AKEOnlinePortHybrid

/-! Honest registration number j consumes a presampled encryption key. The key
remains independent of every earlier enrollment, including corrupt enrollments
that disclose their sampled keys. -/
namespace Foundations.AKEOnlineRecipientEnrollment
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOnlineTickets AKEOnlineDriver
open AKETicketUserHybrid AKEOnlinePortHybrid

def accepts (s : Store) (c : Bool) (id : W) : Bool :=
  !(s.honest.contains id || (!c && s.corrupt.contains id))

def use (j : ℕ) (s : Store) (c : Bool) (id : W) : Bool :=
  accepts s c id && !c && decide (s.honest.length=j)

def insertKey (s : Store) (id enc auth : W) : Event × Store :=
  (event [],{s with registry := (id,⟨enc,auth⟩)::s.registry, honest:=id::s.honest})

noncomputable def register (g : Scheme) (j : ℕ) (s : Store) (c : Bool) (id enc : W) :=
  if use j s c id then (uniformWord g.mac.keyLen).map (insertKey s id enc)
  else enroll g c id s

theorem key_law (g : Scheme) (j : ℕ) (s : Store) (c : Bool) (id : W) :
    (uniformWord g.cipher.keyLen).bind (register g j s c id)=enroll g c id s := by
  change ((uniformWord g.cipher.keyLen).bind fun e => register g j s c id e)=_
  by_cases chosen : use j s c id=true
  · obtain ⟨⟨honest,corrupt⟩,rfl,_⟩ : (id∉s.honest ∧ id∉s.corrupt) ∧ c=false ∧ s.honest.length=j := by
      cases c <;> simpa [use,accepts,and_assoc] using chosen
    simp [register,chosen,enroll,honest,corrupt];rfl
  · simp [register,chosen]

theorem unspent (g : Scheme) (j : ℕ) (s : Store) (c : Bool) (id : W)
    (skip : use j s c id=false) :
    ((uniformWord g.cipher.keyLen).bind fun e => (register g j s c id e).map (fun r => (e,r)))=
      ((enroll g c id s).bind fun r => (uniformWord g.cipher.keyLen).map (fun e => (e,r))) := by
  simp only [register,skip,Bool.false_eq_true,ite_false,← PMF.bind_pure_comp]
  exact PMF.bind_comm ..

theorem inserted (T j : ℕ) (s : Store) (id enc auth : W)
    (fresh : id∉s.honest) (width : s.honest.length<T) (index : s.honest.length=j)
    (prev : At T j s ⟨enc,auth⟩) :
    At T j (insertKey s id enc auth).2 ⟨enc,auth⟩ ∧
      slot T (insertKey s id enc auth).2 id=j := by
  constructor
  · intro name u lookup honest selected
    by_cases eq : name=id
    · subst name
      simp [insertKey] at lookup
      cases lookup
      rfl
    · apply prev name u
      · simpa [insertKey,List.lookup,beq_eq_false_iff_ne.mpr eq] using lookup
      · simpa [insertKey,eq] using honest
      · have old : name∈s.honest := by simpa [insertKey,eq] using honest
        exact (stable T s name id old).symm.trans selected
  · simp [insertKey,slot,List.idxOf_append,List.mem_reverse,fresh,index] <;> omega

end Foundations.AKEOnlineRecipientEnrollment
