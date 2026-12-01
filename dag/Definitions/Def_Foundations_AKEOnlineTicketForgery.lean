import Definitions.Def_Foundations_AKETicketGuard
import Definitions.Def_Foundations_AKEOnlineTicketOrigin
import Definitions.Def_Foundations_MACChallengeIDVerificationPort

/-! Translate the private OnlineTTP issuance journal to the MAC challenge's
signed pairs. A missing delivery is always fresh for its credential-specific
signing history. The verification challenger latches a win even if subsequent
decryption rejects the ciphertext. -/
namespace Foundations.AKEOnlineTicketForgery
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOnlineTickets AKETicketJournal AKETicketMiss
abbrev History := AKETicketMAC.Journal

def pair (a : Attempt) := (message a.peer a.p a.q a.ticket.cipher,a.ticket.tag)
def row (u : Keys) (i : Index) : Option (W × W) :=
  let (e,h,peer,p,q,c,t) := i
  if e=u.enc ∧ h=u.auth then some (message peer p q c,t) else none

def history (u : Keys) (b : Book) : History := b.filterMap (fun x => row u x.1)

theorem exact_row (u : Keys) (i : Index) (peer p q : W) (t : Ticket) :
    row u i=some (message peer p q t.cipher,t.tag) ↔ i=index u peer p q t := by
  rcases i with ⟨e,h,r,x,y,c,z⟩
  simp only [row,index]
  split
  next key =>
    obtain ⟨rfl,rfl⟩ := key
    simp only [Option.some.injEq,Prod.mk.injEq,true_and]
    constructor
    · rintro ⟨msg,tag⟩
      have eq := encodeTuple_injective msg
      simpa [and_assoc] using And.intro eq tag
    · rintro ⟨rfl,rfl,rfl,rfl,rfl⟩;exact ⟨rfl,rfl⟩
  next key => simp_all

theorem absent (u : Keys) (b : Book) (peer p q : W) (t : Ticket) :
    (message peer p q t.cipher,t.tag)∉history u b ↔ b.lookup (index u peer p q t)=none := by
  induction b with
  | nil => simp [history]
  | cons entry bs ih =>
    obtain ⟨i,k⟩ := entry
    by_cases same : i=index u peer p q t
    · have inrow := (exact_row ..).2 same
      subst i
      simp [history,row,index,List.lookup]
    · have unequal := (exact_row u i peer p q t).not.mpr same
      rw [List.lookup]
      simp only [beq_eq_false_iff_ne.mpr (Ne.symm same)]
      cases r : row u i <;> simp_all [history] <;> grind

theorem fresh {g : Scheme} (n : ℕ) (query : Fin 7 × W) (s : AKEJournalHost.Host g) (a : Attempt)
    (hit : missing n query s=some a) : pair a∉history a.st.longTerm s.2.val := by
  apply (absent ..).2
  simpa using (Option.filter_eq_some_iff.mp hit).2

def wire (a : Attempt) := encodeTuple [(pair a).1,(pair a).2]

noncomputable def probe (g : Scheme) (a : Attempt) (H : History) (won : Bool) :=
  (MAC.vqOracle g.mac g.M a.st.longTerm.auth (MAC.verifyOp,wire a) (H,won)).bind fun z =>
    if z.1=encBit true then
      (Cipher.dec g.cipher g.E a.st.longTerm.enc a.ticket.cipher).map fun raw =>
        (if raw.length=g.keyLen then some raw else none,z.2)
    else PMF.pure (none,z.2)

theorem verification {g : Scheme} (n : ℕ) (query : Fin 7 × W) (s : AKEJournalHost.Host g) (a : Attempt)
    (hit : missing n query s=some a) (H : History) (matchLog : ∀ v,v∈H ↔ v∈history a.st.longTerm s.2.val)
    (ok : MAC.IsMsg g.mac (pair a).1) (won : Bool) :
    (probe g a H won).map Prod.fst=read g a.st.longTerm a.peer a.p a.q a.ticket ∧
      ∀ r∈(probe g a H won).support,r.1.isSome=true → r.2.2=true := by
  have newPair : pair a∉H := fun h => fresh n query s a hit ((matchLog _).1 h)
  have parse : decodeArgs 2 (wire a)=some [(pair a).1,(pair a).2] := CPACipher.decodeArgs_encodeTuple [(pair a).1,(pair a).2]
  have law : MAC.vqOracle g.mac g.M a.st.longTerm.auth (MAC.verifyOp,wire a) (H,won)=
      (MAC.accepts g.mac g.M a.st.longTerm.auth (pair a).1 (pair a).2).map (fun v => (encBit v,H,won || v)) := by
    simp [MAC.vqOracle,MAC.signOp,MAC.verifyOp,parse,ok,newPair]
  constructor
  · rw [probe,law,PMF.bind_map,PMF.map_bind,AKEOnlineTickets.read]
    apply Probability.PMF.bind_congr_on_support
    intro v hv
    cases v <;> simp [encBit,PMF.map_comp,Function.comp_def]
  · intro r hr done_
    rw [probe,law,PMF.bind_map] at hr
    obtain ⟨v,hv,hr⟩ := (PMF.mem_support_bind_iff ..).mp hr
    cases v
    · simp [encBit] at hr
      subst r
      contradiction
    · simp [encBit] at hr
      obtain ⟨y,_,h⟩ := hr
      grind

end Foundations.AKEOnlineTicketForgery
