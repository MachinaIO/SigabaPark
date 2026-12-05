import Definitions.Def_Foundations_AKEOnlineClassifier
import Definitions.Def_Foundations_AKEOnlineHybridIssuer
import CslibFrontier.Languages.Probabilistic.RandomOracle.Probabilistic

/-! Terminal OnlineTTP key selection. Honest tickets carry a private key
indexed by issuance. A fresh completion samples this key, and the compatible
completion copies the same value. Intervening records may be present provided
they have distinct session identifiers and do not consume this partner. -/
namespace Foundations.AKEOnlinePartnerKeys
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOnlineTickets AKEOnlineDriver
open AKEOnlineClassifier

def agrees (c : Claim) (i : Finish) := c.right=i.right ∧ c.user=i.user ∧ c.peer=i.peer

theorem corrupt (v : View) (e : Exposure) (rs : List Record) (K : PMF W) (now : ℕ) (c : Claim)
    (i : Finish) (same : agrees c i) (log : v.corrupt=e.corrupt) (peer : c.peer∈v.corrupt) :
    effective K static e rs i now (close v i.sid c).result=PMF.pure (some i.actual) := by
  have mem : i.peer∈e.corrupt := by rw [←log,←same.2.2];exact peer
  simp [close,peer,effective,vulnerable,allowed,mem]

theorem untouched (rs inter : List Record) (r : Record)
    (distinct : ∀ t∈inter,t.inst.sid≠r.inst.sid)
    (free : ∀ t∈inter,t.cls≠connected r.inst.sid)
    (old : linked rs r.inst.sid=false) (first : r.cls=fresh) :
    let updated := inter++r::rs
    updated.find? (fun t => t.inst.sid==r.inst.sid)=some r ∧ linked updated r.inst.sid=false := by
  induction inter with
  | nil => simp [linked,first,fresh,connected] at old ⊢;exact old
  | cons a more ih =>
    have ne := distinct a (by simp)
    have skip := free a (by simp)
    have tail := ih (fun t ht => distinct t (by simp [ht])) (fun t ht => free t (by simp [ht]))
    simpa [linked,beq_eq_false_iff_ne.mpr ne,beq_eq_false_iff_ne.mpr skip] using tail

theorem paired_keys (K : PMF W) (v : View) (e : Exposure) (rs inter : List Record)
    (i l : Finish) (a b : Claim) (j now : ℕ) (key : W)
    (ai : agrees a i) (bl : agrees b l) (roles : b.right=(!a.right)) (users : b.user=a.peer) (peers : b.peer=a.user)
    (ac : a.peer∉v.corrupt) (bc : b.peer∉v.corrupt) (registered : i.peer∈e.honest)
    (left : v.issued.entries.lookup a.key=some j) (right : v.issued.entries.lookup b.key=some j)
    (first : v.available.lookup (j,!a.right,a.peer,a.user)=none)
    (unused : linked rs i.sid=false) (distinct : ∀ t∈inter,t.inst.sid≠i.sid)
    (free : ∀ t∈inter,t.cls≠connected i.sid) :
    let v' := close v i.sid a
    let r : Record := ⟨i,v'.result,some key⟩
    effective K static e rs i now v'.result=K.map some ∧
    effective K static e (inter++r::rs) l now (close v' l.sid b).result=PMF.pure (some key) := by
  obtain ⟨fst,snd⟩ := AKEOnlineClassifier.paired v i.sid l.sid j a b roles users peers ac bc left right first
  have compatible' : compatible l i=true := by
    have comp : l.right=(!i.right) := bl.1 ▸ ai.1 ▸ roles
    have lk : l.peer=i.user := bl.2.2 ▸ ai.2.1 ▸ peers
    have ik : i.peer=l.user := ai.2.2 ▸ bl.2.1 ▸ users.symm
    simp [compatible,lk,ik,comp]
  dsimp only;rw [fst,snd]
  constructor
  · exact fresh_registered K static e rs i now (Or.inl registered)
  · let r : Record := ⟨i,fresh,some key⟩
    obtain ⟨find,link⟩ := untouched rs inter r distinct free unused rfl
    exact copy_fresh K static e _ l now i.sid r find compatible' rfl link

theorem dummy_pair (g : Scheme) (s : Store) (P Q rp rq : W) (u v : Keys)
    (dom : g.keyLen∈g.cipher.msgLens) (hP : P∈s.honest) (hQ : Q∈s.honest)
    {α : Type} (after : Ticket × Ticket → W → PMF α) :
    (AKEOnlineHybridIssuer.samples g s true true P Q u v rp rq).bind (fun z => after z.2 z.1)=
      ((issue g v (AKETicketCPA.dummy g) P rp rq).bind fun tq =>
        (issue g u (AKETicketCPA.dummy g) Q rp rq).map fun tp => (tq,tp)).bind
          (fun pair => (uniformWord g.keyLen).bind (after pair)) := by
  rw [AKEOnlineHybridIssuer.endpoint g s P Q u v rp rq dom,if_pos ⟨hP,hQ⟩,PMF.bind_bind]
  simp [PMF.bind_map,Function.comp_def]

theorem adaptive_reveal {α : Type} (T n : ℕ) (client : ProbOracleComp (fun _ : Fin T => W) α) :
    ((Probability.PMF.pi (fun _ : Fin T => Probability.PMF.uniformOfFintype (Fin n → Bool))).bind fun keys =>
      OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle (fun j => PMF.pure (List.ofFn (keys j)))) client)=
      (ProbOracleComp.runWith (fun j => memoize (fun _ : Fin T => uniformWord n) j) client []).map Prod.fst :=
  RandomOracle.interpret_prob_eq_memoize_map (Function.Embedding.refl (Fin T)) List.ofFn
    (fun _ => Probability.PMF.uniformOfFintype (Fin n → Bool)) (fun _ => uniformWord n) (fun _ => rfl) client

end Foundations.AKEOnlinePartnerKeys
