import Definitions.Def_Foundations_AKEOnlineTerminalView

/-! A public pending partner always references a fresh, unlinked private
completion. The invariant permits arbitrary interleavings and repeated
issuance indices; a matching completion consumes every matching address. -/
namespace Foundations.AKEOnlineAvailablePartners
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOnlineClassifier AKEOnlinePartnerKeys

abbrev Address := ℕ × Bool × W × W
def fits (a : Address) (f : Finish) := a.2.1=f.right ∧ a.2.2.1=f.user ∧ a.2.2.2=f.peer
def pending (v : View) (rs : List Record) :=
  ∀ a i,(a,i)∈v.available → ∃ r,rs.find? (fun t => t.inst.sid==i)=some r ∧
    fits a r.inst ∧ r.cls=fresh ∧ linked rs i=false

def backward (rs : List Record) :=
  ∀ r∈rs,∀ j,r.cls=connected j → ∃ t∈rs,t.inst.sid=j
def distinct (v : View) := ∀ a b i,(a,i)∈v.available → (b,i)∈v.available → a=b
structure Good (v : View) (rs : List Record) : Prop where
  active : pending v rs
  addresses : distinct v
  links : backward rs

theorem empty : Good ({} : View) [] := ⟨by simp [pending],by simp [distinct],by simp [backward]⟩

theorem lookup_mem (xs : List (Address × ℕ)) (a : Address) (i : ℕ) (h : xs.lookup a=some i) : (a,i)∈xs := by
  induction xs with
  | nil => simp at h
  | cons hd tl ih =>
    obtain ⟨b,k⟩ := hd
    by_cases eq : a=b
    · subst b;simp at h;subst k;simp
    · exact List.mem_cons_of_mem _ (ih (by simpa [List.lookup,beq_eq_false_iff_ne.mpr eq] using h))

private theorem earlier (v : View) (rs : List Record) (a : Address) (j : ℕ) (good : Good v rs)
    (h : (a,j)∈v.available) : ∃ r∈rs,r.inst.sid=j := by
  obtain ⟨r,find,_⟩ := good.active a j h
  have valid : (fun t : Record => t.inst.sid==j) r=true := List.find?_some (p:=fun t : Record => t.inst.sid==j) find
  exact ⟨r,List.mem_of_find?_eq_some find,beq_iff_eq.mp valid⟩

private theorem unlinked (rs : List Record) (i : ℕ) (good : backward rs) (unused : ∀ r∈rs,r.inst.sid≠i) :
    linked rs i=false := by
  cases h : linked rs i with
  | false => rfl
  | true =>
    obtain ⟨r,hr,eq⟩ := List.any_eq_true.mp h
    obtain ⟨t,ht,id⟩ := good r hr i (beq_iff_eq.mp eq)
    exact False.elim (unused t ht id)

private theorem carry (old new : View) (rs : List Record) (f : Finish) (val : Option W)
    (good : Good old rs) (unused : ∀ r∈rs,r.inst.sid≠f.sid)
    (remaining : ∀ a i,(a,i)∈new.available → (a,i)∈old.available)
    (safe : ∀ a i,(a,i)∈new.available → new.result≠connected i)
    (ref : ∀ i,new.result=connected i → ∃ r∈rs,r.inst.sid=i) :
    Good new (⟨f,new.result,val⟩::rs) := by
  constructor
  · intro a i ha
    obtain ⟨r,find,F,cls,hl⟩ := good.active a i (remaining _ _ ha)
    obtain ⟨t,ht,id⟩ := earlier old rs a i good (remaining _ _ ha)
    have ne : f.sid≠i := fun eq => unused t ht (id.trans eq.symm)
    exact ⟨r,by simpa [beq_eq_false_iff_ne.mpr ne] using find,F,cls,
      by simpa [linked,beq_eq_false_iff_ne.mpr (safe a i ha)] using hl⟩
  · intro a b i ha hb
    exact good.addresses a b i (remaining _ _ ha) (remaining _ _ hb)
  · intro r hr i hi
    rcases List.mem_cons.mp hr with rfl|h
    · obtain ⟨t,ht,id⟩ := ref i hi
      exact ⟨t,List.mem_cons_of_mem _ ht,id⟩
    · obtain ⟨t,ht,id⟩ := good.links _ h _ hi
      exact ⟨t,List.mem_cons_of_mem _ ht,id⟩

theorem update (v : View) (rs : List Record) (f : Finish) (c : Claim) (val : Option W)
    (good : Good v rs) (unused : ∀ r∈rs,r.inst.sid≠f.sid) (same : agrees c f) :
    let v' := close v f.sid c
    Good v' (⟨f,v'.result,val⟩::rs) := by
  unfold close
  split
  · exact carry v _ rs f val good unused (by simp) (by simp [vulnerable,connected]) (by simp [vulnerable,connected])
  split
  · exact carry v _ rs f val good unused (by simp) (by simp [vulnerable,connected]) (by simp [vulnerable,connected])
  dsimp only
  split
  next j h =>
    have found := lookup_mem _ _ _ h
    apply carry v _ rs f val good unused
    · intro a i mem;exact (List.mem_filter.mp mem).1
    · intro a i mem eq
      have ids : j=i := Option.some.inj (Option.some.inj eq)
      subst i
      have addrs := good.addresses _ _ j (List.mem_filter.mp mem).1 found
      have n := (List.mem_filter.mp mem).2
      simp [addrs] at n
    · intro i hi
      have eq : j=i := Option.some.inj (Option.some.inj hi)
      subst i;exact earlier _ _ _ _ good found
  next j h =>
    constructor
    · intro a i mem
      rcases List.mem_cons.mp mem with eq|prior
      · cases eq
        exact ⟨(⟨f,fresh,val⟩ : Record),by simp,same,rfl,by simpa [linked,fresh,connected] using unlinked rs f.sid good.links unused⟩
      · obtain ⟨r,find,F,cls,hl⟩ := good.active a i prior
        obtain ⟨t,ht,id⟩ := earlier _ _ _ _ good prior
        have ne : f.sid≠i := fun eq => unused t ht (id.trans eq.symm)
        exact ⟨r,by simpa [beq_eq_false_iff_ne.mpr ne] using find,F,cls,by simpa [linked,fresh,connected] using hl⟩
    · intro a b i ha hb
      rcases List.mem_cons.mp ha with ha|ha <;> rcases List.mem_cons.mp hb with hb|hb
      · cases ha;cases hb;rfl
      · cases ha;obtain ⟨t,ht,id⟩ := earlier _ _ _ _ good hb;exact False.elim (unused _ ht id)
      · cases hb;obtain ⟨t,ht,id⟩ := earlier _ _ _ _ good ha;exact False.elim (unused _ ht id)
      · exact good.addresses _ _ _ ha hb
    · intro r hr i hi
      rcases List.mem_cons.mp hr with rfl|prior
      · change fresh=connected i at hi;simp [fresh,connected] at hi
      · obtain ⟨t,ht,id⟩ := good.links _ prior _ hi
        exact ⟨t,List.mem_cons_of_mem _ ht,id⟩

end Foundations.AKEOnlineAvailablePartners
