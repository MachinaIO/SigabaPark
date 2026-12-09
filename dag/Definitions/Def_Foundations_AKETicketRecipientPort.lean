import Definitions.Def_Foundations_AKETicketUserHybrid

/-! A single external left/right encryption port handles both tickets when
the selected recipient fills both roles. In a mixed session it receives an
equal-message query. The selected branch uses only the recipient's MAC key. -/
namespace Foundations.AKETicketRecipientPort
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOnlineTickets AKEOnlineDriver
open AKETicketUserHybrid AKETicketCPA AKEOnlineHybridIssuer

noncomputable def external (g : Scheme) (O : LR) (protect : Bool) (auth k peer rp rq : W) :=
  (O (0,encodeTuple [k,if protect then dummy g else k]) ()).bind fun z =>
    (MAC.sign g.mac g.M auth (message peer rp rq z.1)).map fun t => (⟨z.1,t⟩ : Ticket)

theorem external_law (g : Scheme) (u : Keys) (b protect : Bool) (k peer rp rq : W)
    (hk : k.length=g.keyLen) (domain : g.keyLen∈g.cipher.msgLens) :
    external g (oracle g u b) protect u.auth k peer rp rq=
      issue g u (if b && protect then dummy g else k) peer rp rq := by
  cases protect with
  | true => simpa [external,AKETicketCPA.ticket] using replaced g u b k peer rp rq hk domain
  | false =>
    have ok : Cipher.IsMsg g.cipher k := by change k.length∈_;rwa [hk]
    simp [external,oracle,CPACipher.cpaOracle,CPACipher.lorPair,EtM.decodeArgs_pair,ok,issue,
      PMF.bind_map,Function.comp_def]

noncomputable def recipient (g : Scheme) (T j : ℕ) (s : Store) (O : LR) (protect : Bool)
    (id : W) (u : Keys) (k peer rp rq : W) :=
  if id∈s.honest ∧ slot T s id=j then external g O protect u.auth k peer rp rq else
    issue g u (if bit T j s id && protect then dummy g else k) peer rp rq

def stageIndex (j : ℕ) (b : Bool) := if b then j+1 else j

theorem selected (T j : ℕ) (s : Store) (id : W) (b : Bool) :
    bit T (stageIndex j b) s id=if slot T s id=j then b else bit T j s id := by
  cases b
  · by_cases h : slot T s id=j <;> simp [stageIndex,bit,h]
  · exact one .. 

theorem recipient_law (g : Scheme) (T j : ℕ) (s : Store) (target u : Keys) (id : W)
    (hit : id∈s.honest → slot T s id=j → u.enc=target.enc) (k peer rp rq : W)
    (hk : k.length=g.keyLen) (domain : g.keyLen∈g.cipher.msgLens) (b protect : Bool) (safe : protect=true → id∈s.honest) :
    recipient g T j s (oracle g target b) protect id u k peer rp rq =
    ticket g (oracle g u (bit T (stageIndex j b) s id && protect)) u.auth k peer rp rq := by
  rw [replaced g _ _ _ _ _ _ hk domain,selected]
  by_cases honest : id∈s.honest
  · by_cases h : slot T s id=j
    · have eq : oracle g target b=oracle g u b := by simp only [oracle,hit honest h]
      simp [recipient,h,honest,eq,external_law g u b protect k peer rp rq hk domain]
    · simp [recipient,h]
  · have off : protect=false := by cases protect <;> simp_all
    simp [recipient,honest,off]

noncomputable def pair (g : Scheme) (T j : ℕ) (s : Store) (O : LR)
    (p q : W) (u v : Keys) (rp rq : W) :=
  let protect := s.honest.contains p && s.honest.contains q
  (uniformWord g.keyLen).bind fun k =>
    (recipient g T j s O protect q v k p rp rq).bind fun tq =>
      (recipient g T j s O protect p u k q rp rq).map fun tp => (k,tq,tp)

theorem pair_law (g : Scheme) (T j : ℕ) (s : Store) (target : Keys) (b : Bool) (p q : W)
    (u v : Keys) (rp rq : W) (domain : g.keyLen∈g.cipher.msgLens)
    (left : p∈s.honest → slot T s p=j → u.enc=target.enc) (right : q∈s.honest → slot T s q=j → v.enc=target.enc) :
    pair g T j s (oracle g target b) p q u v rp rq =
      samples g s (bit T (stageIndex j b) s p) (bit T (stageIndex j b) s q) p q u v rp rq := by
  unfold pair samples hybrid
  apply Probability.PMF.bind_congr_on_support
  intro k hk
  have len := BitString.length_of_mem_support_uniformList hk
  let protect := s.honest.contains p && s.honest.contains q
  have admissible (h : protect=true) : p∈s.honest ∧ q∈s.honest := by simpa [protect] using h
  rw [recipient_law g T j s target v q right k p rp rq len domain b protect (fun h => (admissible h).2),
    recipient_law g T j s target u p left k q rp rq len domain b protect (fun h => (admissible h).1)]

end Foundations.AKETicketRecipientPort
