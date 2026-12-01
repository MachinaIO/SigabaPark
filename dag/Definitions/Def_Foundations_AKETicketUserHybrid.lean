import Definitions.Def_Foundations_AKEOnlineCipherHybrid

/-! # Recipient-indexed CPA hybrids in the seven-channel OnlineTTP game
Honest identities are indexed in registration order. A transition changes
only tickets for its selected index, on both sides of a self-session. Mixed
honest/corrupt issuances keep their real plaintext. The endpoints are the
genuine and double-dummy full experiments, including all delivery calls.
-/
namespace Foundations.AKETicketUserHybrid
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOnlineTickets AKEOnlineDriver AKETicketJournal
open AKEOnlineHybridIssuer AKEOnlineCipherHybrid AKEWireCheck

def slot (T : ℕ) (s : Store) (id : W) := min T (s.honest.reverse.idxOf id)
def bit (T j : ℕ) (s : Store) (id : W) := decide (slot T s id<j)

theorem known (T : ℕ) (s : Store) (id : W) (h : id∈s.honest) (bounded : s.honest.length≤T) :
    slot T s id=s.honest.reverse.idxOf id := by
  have ix := List.idxOf_lt_length_of_mem (List.mem_reverse.mpr h)
  exact Nat.min_eq_right ((by simpa using ix : s.honest.reverse.idxOf id<s.honest.length).le.trans bounded)

theorem stable (T : ℕ) (s : Store) (id newId : W) (h : id∈s.honest) :
    slot T {s with honest:=newId::s.honest} id=slot T s id := by
  simp [slot,List.idxOf_append,List.mem_reverse.mpr h]

theorem one (T j : ℕ) (s : Store) (id : W) :
    bit T (j+1) s id=if slot T s id=j then true else bit T j s id := by
  by_cases eq : slot T s id=j
  · simp [bit,eq]
  · have iff : slot T s id<j+1 ↔ slot T s id<j := by omega
    simp [bit,eq,iff]

noncomputable def issuer (g : Scheme) (T n j : ℕ) (w : W) (s : Store) (b : Book) :=
  issueWith g T n (fun p q u v rp rq =>
    samples g s (bit T j s p) (bit T j s q) p q u v rp rq) w s b

noncomputable def driver (g : Scheme) (T n j : ℕ) : Driver Raw :=
  let call := fun (q : Fin 7 × W) (h : Raw) =>
    if q.1=4 then
      issuer g T n j q.2 {h.1 with ticks:=h.1.ticks+1} h.2
    else (machine g T n false false).step q h
  {machine g T n false false with step := call}

theorem endpoints (g : Scheme) (T n : ℕ) :
    driver g T n 0=machine g T n false false ∧ driver g T n (T+1)=machine g T n true true := by
  have point (all : Bool) (j : ℕ) (hj : ∀ s id,bit T j s id=all) :
      driver g T n j=machine g T n all all := by
    dsimp only [driver,machine]
    congr 1
    funext q h
    by_cases eq : q.1=4
    · have no : missed n q h=none := by simp [missed,AKETicketMiss.seen,eq]
      simp [eq,no,raw,issuer,hj]
    · cases e : missed n q h <;> simp [eq,raw,e]
  exact ⟨point false 0 (by simp [bit]),point true (T+1) (by intro s id;simp [bit,slot])⟩

noncomputable def probability (g : Scheme) (n j : ℕ) (pf : Partner) (ideal : Bool) (A : Machine 7) (params : W) :=
  prob (experiment (driver g A.time n j) pf (uniformWord g.keyLen) static ideal A params) (·=[true])

theorem loss (g : Scheme) (n : ℕ) (pf : Partner) (ideal : Bool) (A : Machine 7) (params : W) :
    |prob (experiment (machine g A.time n false false) pf (uniformWord g.keyLen) static ideal A params) (·=[true])-
      prob (experiment (machine g A.time n true true) pf (uniformWord g.keyLen) static ideal A params) (·=[true])| ≤
      ∑ j∈Finset.range (A.time+1),|probability g n j pf ideal A params-probability g n (j+1) pf ideal A params| := by
  let f := fun j => probability g n j pf ideal A params
  have chain (l : ℕ) : |f 0-f l|≤∑ j∈Finset.range l,|f j-f (j+1)| := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [Finset.sum_range_succ]
      exact (abs_sub_le _ (f l) _).trans (add_le_add ih le_rfl)
  simpa [f,probability,(endpoints g A.time n).1,(endpoints g A.time n).2] using chain (A.time+1)

end Foundations.AKETicketUserHybrid
