import Definitions.Def_Foundations_AKEOnlineBlindIssuer

/-! Enrollment for a one-recipient CPA client. A selected registration
samples only the complementary MAC key. Later registration reprojects the
roster, without needing to recover a previously erased value. -/
namespace Foundations.AKEOnlineBlindEnrollment
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOnlineTickets AKEOnlineDriver AKEOnlineBlindDelivery
open AKEOnlineBlindIssuer AKEOnlineRecipientEnrollment AKETicketUserHybrid

def selected (T j : ℕ) (s : Store) (id : W) : Prop := id∈s.honest ∧ slot T s id=j

theorem erase_twice (T j : ℕ) (s t : Store) (h : ∀ id,selected T j s id → selected T j t id)
    (id : W) (k : Keys) : erase T j t id (erase T j s id k)=erase T j t id k := by
  by_cases old : selected T j s id
  · have new := h id old
    change id∈s.honest ∧ slot T s id=j at old
    change id∈t.honest ∧ slot T t id=j at new
    simp [erase,old,new]
  · change ¬(id∈s.honest ∧ slot T s id=j) at old
    simp only [erase,if_neg old]

theorem extendInsert (T j : ℕ) (s t : Store) (id : W)
    (h : t.honest=s.honest ∨ t.honest=id::s.honest) : ∀ u,selected T j s u → selected T j t u := by
  intro u old
  obtain ⟨hu,hj⟩ := old
  rcases h with h|h
  · exact ⟨h ▸ hu,by simpa [slot,h] using hj⟩
  · refine ⟨h ▸ List.mem_cons_of_mem id hu,?_⟩
    simp [slot,h,List.idxOf_append,List.mem_reverse.mpr hu] at hj ⊢
    exact hj

private theorem map_sessions (f f' : Mask) (xs : List Session) (h : ∀ id k,f' id (f id k)=f' id k) :
    (xs.map (session f)).map (session f')=xs.map (session f') := by
  simp [List.map_map,Function.comp_def,session,h]
private theorem map_roster (f f' : Mask) (r : List (W × Keys)) (h : ∀ id k,f' id (f id k)=f' id k) :
    (r.map fun (p : W × Keys) => (p.1,f p.1 p.2)).map (fun p => (p.1,f' p.1 p.2))=
      r.map fun p => (p.1,f' p.1 p.2) := by
  simp [List.map_map,Function.comp_def,h]
def snapshot (T j : ℕ) (s : Store) := store (erase T j s) s

private theorem idem (T j : ℕ) (s : Store) : snapshot T j (snapshot T j s)=snapshot T j s := by
  have comb := erase_twice T j s s (fun _ h => h)
  have eq : erase T j (snapshot T j s)=erase T j s := rfl
  simp only [snapshot,eq,store]
  congr 1
  · exact map_roster _ _ _ comb
  · exact map_sessions _ _ _ comb

def insert (s : Store) (cor : Bool) (id : W) (k : Keys) :=
  let t := {s with registry:=(id,k)::s.registry}
  if cor then (event (keyWord k),trace {t with corrupt:=id::s.corrupt} (encodeTuple [unary 0,id]))
  else (event [],{t with honest:=id::s.honest})

def snapshotOut (T j : ℕ) (r : Event × Store) := (r.1,snapshot T j r.2)

theorem projected (T j : ℕ) (s : Store) (cor : Bool) (id : W) (k : Keys) :
    snapshotOut T j (insert (snapshot T j s) cor id k)=snapshotOut T j (insert s cor id k) := by
  let t := (insert s cor id k).2
  have mono : ∀ u,selected T j s u → selected T j t u := extendInsert _ _ s t id (by cases cor <;> simp [t,insert,trace])
  have comb := erase_twice T j s t mono
  have hs := map_sessions (erase T j s) (erase T j t) s.sessions comb
  have hr := map_roster (erase T j s) (erase T j t) s.registry comb
  cases cor <;>
    simp only [snapshotOut,snapshot,insert,Bool.false_eq_true,ite_false,ite_true,trace,store,List.map_cons] at hs hr ⊢ <;>
    change _ = _ <;> congr 2 <;> first | exact hs | exact hr | (congr 1 <;> exact hr)

noncomputable def enrollPublic (g : Scheme) (T j : ℕ) (s : Store) (c : Bool) (id : W) :
    PMF (Event × Store) :=
  if accepts s c id then
    let finish := fun (e a : W) => snapshotOut T j (insert s c id ⟨e,a⟩)
    if use j s c id then (uniformWord g.mac.keyLen).map (finish (List.replicate g.cipher.keyLen false))
    else (uniformWord g.cipher.keyLen).bind fun e => (uniformWord g.mac.keyLen).map (finish e)
  else PMF.pure (event [],s)

theorem hidden (T j : ℕ) (s : Store) (id e e' a : W)
    (new : id∉s.honest) (index : s.honest.length=j) (hj : j≤T) (len : e.length=e'.length) :
    snapshotOut T j (insert s false id ⟨e,a⟩)=snapshotOut T j (insert s false id ⟨e',a⟩) := by
  have sel : slot T {s with honest:=id::s.honest} id=j := by
    simp [slot,List.idxOf_append,List.mem_reverse,new,index,hj]
  let f := erase T j {s with honest:=id::s.honest}
  have eq : f id ⟨e,a⟩=f id ⟨e',a⟩ := by simp [f,erase,sel,len]
  change (_, {s with registry:=(id,f id ⟨e,a⟩)::_,honest:=id::s.honest,sessions:=_}) =
    (_, {s with registry:=(id,f id ⟨e',a⟩)::_,honest:=id::s.honest,sessions:=_})
  rw [eq];rfl

theorem law (g : Scheme) (T j : ℕ) (hj : j≤T) (s : Store) (c : Bool) (id : W) :
    (enroll g c id s).map (snapshotOut T j) = enrollPublic g T j (snapshot T j s) c id := by
  have acc : accepts (snapshot T j s) c id=accepts s c id := rfl
  have use' : use j (snapshot T j s) c id=use j s c id := rfl
  by_cases banned : id∈s.honest ∨ (!c && s.corrupt.contains id)
  · have off : accepts s c id=false := by cases c <;> simp [accepts] at banned ⊢ <;> tauto
    simp only [enroll,if_pos banned,PMF.pure_map,enrollPublic,acc,off,Bool.false_eq_true,ite_false];rfl
  · have on : accepts s c id=true := by cases c <;> simp [accepts] at banned ⊢ <;> tauto
    simp only [enroll,banned,ite_false,PMF.map_bind,enrollPublic,acc,on,ite_true,use']
    by_cases targ : use j s c id=true
    · obtain ⟨hc,ix⟩ : c=false ∧ s.honest.length=j := by cases c <;> simpa [use,on] using targ
      subst c
      rw [if_pos targ,←PMF.bind_const (uniformWord g.cipher.keyLen)
        ((uniformWord g.mac.keyLen).map _)]
      apply Probability.PMF.bind_congr_on_support
      intro e he
      rw [PMF.map_comp]
      apply Probability.PMF.map_congr_on_support
      intro a _
      exact (hidden _ _ _ _ e _ a (by tauto) ix hj (by simp [BitString.length_of_mem_support_uniformList he])).trans
        (projected T j s false id _).symm
    · rw [if_neg targ]
      apply Probability.PMF.bind_congr_on_support
      intro e he
      rw [PMF.map_comp]
      apply Probability.PMF.map_congr_on_support
      intro a _
      exact (projected T j s c id ⟨e,a⟩).symm
end Foundations.AKEOnlineBlindEnrollment
