import Definitions.Def_Foundations_AKEOnlineRecipientEnrollment

/-! Hidden-key recipients can index issued tickets using only the complementary
credential. This journal is exact whenever that credential determines the
registered pair. The roster includes earlier versions of corrupt registrations. -/
namespace Foundations.AKEOnlinePublicJournal
open SigabaNeo Cslib AKEPartner AKEOnlineTickets AKEOnlineDriver AKETicketJournal

abbrev Roster := List (W × Keys)
abbrev PublicIndex := W × W × W × W × W × W
abbrev PublicBook := List (PublicIndex × W)
def credential (mac : Bool) (u : Keys) := if mac then u.enc else u.auth

def visible (mac : Bool) (i : Index) : PublicIndex :=
  let (e,a,peer,p,q,c,t) := i
  (credential mac ⟨e,a⟩,peer,p,q,c,t)
def redact (mac : Bool) (b : Book) : PublicBook := b.map (fun r => (visible mac r.1,r.2))
def publicIndex (other peer p q : W) (t : Ticket) : PublicIndex :=
  (other,peer,p,q,t.cipher,t.tag)
def log (b : PublicBook) (p q rp rq left right : W) (z : W × Ticket × Ticket) :=
  (publicIndex right p rp rq z.2.1,z.1)::(publicIndex left q rp rq z.2.2,z.1)::b

theorem issuance (mac : Bool) (b : Book) (p q rp rq : W) (u v : Keys) (z : W × Ticket × Ticket) :
    redact mac (add b p q rp rq u v z)=log (redact mac b) p q rp rq (credential mac u) (credential mac v) z := rfl

def registered (r : Roster) (u : Keys) := ∃ id,(id,u)∈r
def determines (mac : Bool) (r : Roster) :=
  ∀ u v, registered r u → registered r v → credential mac u=credential mac v → u=v
def credentials (i : Index) : Keys := ⟨i.1,i.2.1⟩
def covers (r : Roster) (b : Book) := ∀ row∈b,registered r (credentials row.1)

theorem enroll_fresh (mac : Bool) (r : Roster) (w : W) (k : Keys) (old : determines mac r)
    (fresh : ∀ u,registered r u → credential mac k≠credential mac u) : determines mac ((w,k)::r) := by
  rintro u v ⟨a,ha⟩ ⟨b,hb⟩ eq
  simp only [List.mem_cons,Prod.mk.injEq] at ha hb
  rcases ha with ⟨_,rfl⟩|ha <;> rcases hb with ⟨_,rfl⟩|hb
  · rfl
  · exact False.elim (fresh v ⟨b,hb⟩ eq)
  · exact False.elim (fresh u ⟨a,ha⟩ eq.symm)
  · exact old u v ⟨a,ha⟩ ⟨b,hb⟩ eq

theorem log_covered (r : Roster) (b : Book) (p q rp rq : W) (u v : Keys) (z : W × Ticket × Ticket)
    (old : covers r b) (hu : registered r u) (hv : registered r v) : covers r (add b p q rp rq u v z) := by
  intro e he
  rcases List.mem_cons.mp he with rfl|tail
  · exact hv
  rcases List.mem_cons.mp tail with rfl|tail
  · exact hu
  · exact old _ tail

theorem index_eq (mac : Bool) (r : Roster) (i j : Index) (good : determines mac r)
    (hi : registered r (credentials i)) (hj : registered r (credentials j)) :
    visible mac i=visible mac j ↔ i=j := by
  obtain ⟨e,a,b,c,d,f,t⟩ := i
  obtain ⟨e',a',b',c',d',f',t'⟩ := j
  constructor
  · intro h
    change (credential mac ⟨e,a⟩,b,c,d,f,t)=(credential mac ⟨e',a'⟩,b',c',d',f',t') at h
    simp only [Prod.mk.injEq] at h
    have same := good _ _ hi hj h.1
    cases same
    simp_all [credentials]
  · exact congrArg (visible mac)

theorem lookup (mac : Bool) (r : Roster) (b : Book) (i : Index) (good : determines mac r)
    (stored : covers r b) (who : registered r (credentials i)) :
    (redact mac b).lookup (visible mac i)=b.lookup i := by
  induction b with
  | nil => rfl
  | cons e bs ih =>
    obtain ⟨j,v⟩ := e
    have registeredRow := stored (j,v) (by simp)
    have rest : covers r bs := fun row hr => stored _ (List.mem_cons_of_mem _ hr)
    have he := index_eq mac r i j good who registeredRow
    by_cases h : i=j
    · subst j;simp [redact,List.lookup]
    · have hp := he.not.mpr h
      simpa only [redact,List.map_cons,List.lookup,beq_eq_false_iff_ne.mpr h,beq_eq_false_iff_ne.mpr hp] using ih rest

end Foundations.AKEOnlinePublicJournal
