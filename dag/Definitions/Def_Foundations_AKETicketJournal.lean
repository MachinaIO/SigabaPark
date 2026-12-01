import Definitions.Def_Foundations_AKEOnlineDelivery

/-! # Replacing decryption of issued OnlineTTP tickets by a private journal
Each genuine TTP issuance records the sampled key under both authenticated
ticket tuples and the recipient's long-term credentials. Repeated tuples and
coincident roles are allowed. Correctness implies every successful journal
lookup returns precisely the key that the genuine recipient would obtain.
-/
namespace Foundations.AKETicketJournal
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOnlineTickets AKEOnlineDriver

abbrev Index := W × W × W × W × W × W × W
abbrev Book := List (Index × W)
def index (u : Keys) (peer rP rQ : W) (t : Ticket) : Index :=
  (u.enc,u.auth,peer,rP,rQ,t.cipher,t.tag)
def add (book : Book) (p q rP rQ : W) (u v : Keys) (z : W × Ticket × Ticket) : Book :=
  (index v p rP rQ z.2.1,z.1)::(index u q rP rQ z.2.2,z.1)::book

noncomputable def decode (g : Scheme) (i : Index) :=
  let (enc,auth,peer,p,q,c,t) := i
  AKEOnlineTickets.read g ⟨enc,auth⟩ peer p q ⟨c,t⟩

def Sound (g : Scheme) (b : Book) := ∀ i k,(i,k)∈b → decode g i=PMF.pure (some k)

theorem preserve (g : Scheme) (p q rP rQ : W) (u v : Keys) (b : Book)
    (prior : Sound g b) (he : Cipher.Correct g.cipher g.E) (hm : MAC.Correct g.mac g.M)
    (hu : admissible g u q rP rQ) (hv : admissible g v p rP rQ)
    (z : W × Ticket × Ticket) (hz : z∈(distribute g p q u v rP rQ).support) :
    Sound g (add b p q rP rQ u v z) := by
  obtain ⟨eq,ep⟩ := agreement g p q u v rP rQ he hm hu hv z hz
  intro i k h
  rcases List.mem_cons.mp h with h|h
  · cases h;exact eq
  rcases List.mem_cons.mp h with h|h
  · cases h;exact ep
  exact prior _ _ h

noncomputable def cached (g : Scheme) (b : Book) (s : Store) (i : ℕ) (st : Session)
    (w peer p q : W) (t : Ticket) :=
  match b.lookup (index st.longTerm peer p q t) with
  | some k => PMF.pure (completed s i st w peer k)
  | none => consume g s i st w peer p q t

private theorem recorded (b : Book) (i : Index) (k : W) (h : b.lookup i=some k) : (i,k)∈b := by
  induction b with
  | nil => cases h
  | cons e es ih =>
    obtain ⟨j,v⟩ := e
    by_cases eq : i=j
    · subst j;simp [List.lookup] at h;subst v;simp
    · simp [List.lookup,beq_eq_false_iff_ne.mpr eq] at h
      exact List.mem_cons_of_mem _ (ih h)

theorem hit (g : Scheme) (b : Book) (sound : Sound g b) (s : Store) (i : ℕ) (st : Session)
    (w peer p q : W) (t : Ticket) : cached g b s i st w peer p q t=consume g s i st w peer p q t := by
  unfold cached
  split
  next k h =>
    have law := sound _ _ (recorded _ _ _ h)
    change AKEOnlineTickets.read g st.longTerm peer p q t=PMF.pure (some k) at law
    simp [consume,law]
  next => rfl

end Foundations.AKETicketJournal
