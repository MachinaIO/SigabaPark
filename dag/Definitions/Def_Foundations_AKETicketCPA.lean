import Definitions.Def_Foundations_AKEOnlineTickets
import Definitions.Def_Foundations_CPACipher

/-! # OnlineTTP encryption hybrids for the two recipient tickets
The actual CPA oracle encrypts the issuer key or a fixed dummy of the same
length. Its ciphertext goes into the recipient's genuine MAC message. After
both replacements the ticket pair is independent of the key returned to the
session. Each recipient still receives its own fresh encryption and tag.
-/
namespace Foundations.AKETicketCPA
open SigabaNeo Cslib AKEPartner AKEOnlineTickets

abbrev LR := Fin 1 × W → StateT Unit PMF W
def dummy (g : Scheme) : W := List.replicate g.keyLen false

noncomputable def ticket (g : Scheme) (O : LR) (auth k peer p q : W) : PMF Ticket :=
  (O (0,encodeTuple [k,dummy g]) ()).bind fun r =>
    (MAC.sign g.mac g.M auth (message peer p q r.1)).map fun t => ⟨r.1,t⟩

noncomputable def oracle (g : Scheme) (u : Keys) (b : Bool) : LR :=
  CPACipher.cpaOracle g.cipher (Cipher.enc g.cipher g.E u.enc) b

theorem replaced (g : Scheme) (u : Keys) (b : Bool) (k peer p q : W) (hk : k.length=g.keyLen)
    (domain : g.keyLen∈g.cipher.msgLens) :
    ticket g (oracle g u b) u.auth k peer p q=issue g u (if b then dummy g else k) peer p q := by
  have parse : decodeArgs 2 (encodeTuple [k,dummy g])=some [k,dummy g] := CPACipher.decodeArgs_encodeTuple [k,dummy g]
  have ok : Cipher.IsMsg g.cipher k := by change k.length∈_;rwa [hk]
  have alt : Cipher.IsMsg g.cipher (dummy g) := by simpa [Cipher.IsMsg,HasLen,dummy] using domain
  have width : k.length=(dummy g).length := by simp [dummy,hk]
  simp [ticket,oracle,CPACipher.cpaOracle,CPACipher.lorPair,parse,ok,alt,width,issue,PMF.bind_map,Function.comp_def]

noncomputable def hybrid (g : Scheme) (left right : LR) (am bm p q rP rQ : W) :=
  (uniformWord g.keyLen).bind fun k => (ticket g right bm k p rP rQ).bind fun tq =>
    (ticket g left am k q rP rQ).map fun tp => (k,tq,tp)

theorem endpoints (g : Scheme) (u v : Keys) (p q rP rQ : W) (domain : g.keyLen∈g.cipher.msgLens) :
    hybrid g (oracle g u false) (oracle g v false) u.auth v.auth p q rP rQ=distribute g p q u v rP rQ ∧
    hybrid g (oracle g u true) (oracle g v true) u.auth v.auth p q rP rQ=
      ((issue g v (dummy g) p rP rQ).bind fun tq => (issue g u (dummy g) q rP rQ).map fun tp => (tq,tp)).bind
        (fun pair => (uniformWord g.keyLen).map fun k => (k,pair)) := by
  have eqn (b : Bool) :
      hybrid g (oracle g u b) (oracle g v b) u.auth v.auth p q rP rQ=
        (uniformWord g.keyLen).bind fun k =>
          (issue g v (if b then dummy g else k) p rP rQ).bind fun tq =>
            (issue g u (if b then dummy g else k) q rP rQ).map fun tp => (k,tq,tp) := by
    apply Probability.PMF.bind_congr_on_support
    intro k hk
    have h := BitString.length_of_mem_support_uniformList hk
    simp only [replaced g _ b _ _ _ _ h domain]
  constructor
  · exact eqn false
  · rw [eqn];simp only [ite_true]
    rw [PMF.bind_comm (uniformWord g.keyLen) ((issue g v (dummy g) p rP rQ))]
    simp only [PMF.bind_bind,PMF.bind_map,Function.comp_def]
    apply Probability.PMF.bind_congr_on_support
    intro tq _
    simp only [←PMF.bind_pure_comp,Function.comp_def]
    apply PMF.bind_comm

end Foundations.AKETicketCPA
