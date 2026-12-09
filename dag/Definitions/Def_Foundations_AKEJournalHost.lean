import Definitions.Def_Foundations_AKETicketJournal
import Definitions.Def_Foundations_AKEGameProjection

/-! # Adaptive OnlineTTP experiment with journal-backed ticket acceptance
The issuing port records both authenticators against the same session key.
On delivery either recipient uses the journal for an issued ticket and the
original verifier on a miss. The full real and effective-key experiments
project to their original seven-channel laws at every adversarial clock.
-/
namespace Foundations.AKEJournalHost
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOnlineTickets AKEOnlineDriver AKETicketJournal AKEWireCheck AKEClockDomains

structure Context (g : Scheme) (T n : ℕ) : Prop where
  domain : Covers g.mac.msgLens (macBound g T n)
  keys : g.keyLen∈g.cipher.msgLens
  enc : Cipher.Correct g.cipher g.E
  auth : MAC.Correct g.mac g.M

abbrev Books (g : Scheme) := {b : Book // Sound g b}
abbrev Host (g : Scheme) := Store × Books g
def empty (g : Scheme) : Books g := ⟨[],by simp [Sound]⟩

private theorem admits (g : Scheme) (T n : ℕ) (C : Context g T n) (u : Keys) (peer p q : W)
    (eu : u.enc.length=g.cipher.keyLen) (au : u.auth.length=g.mac.keyLen) (ip : peer.length≤T)
    (np : p.length=n) (nq : q.length=n) : admissible g u peer p q := by
  refine ⟨eu,au,?_⟩
  intro k hk
  refine ⟨show k.length∈g.cipher.msgLens by simpa only [hk] using C.keys,?_⟩
  intro c hc
  have width := ElGamalR.length_out1_le g.E Cipher.Alg.enc _ _ c hc
  apply C.domain
  simp [message,macBound,GGM.length_encodeTuple'];omega

noncomputable def registered (g : Scheme) (T n : ℕ) (C : Context g T n) (b : Books g)
    (p q rP rQ : W) (u v : Keys) (z : W × Ticket × Ticket) : Books g := by
  classical
  exact if fit : u.enc.length=g.cipher.keyLen ∧ u.auth.length=g.mac.keyLen ∧
      v.enc.length=g.cipher.keyLen ∧ v.auth.length=g.mac.keyLen ∧ p.length≤T ∧ q.length≤T ∧
      rP.length=n ∧ rQ.length=n then
    if hz : z∈(distribute g p q u v rP rQ).support then
      ⟨add b.val p q rP rQ u v z,preserve _ _ _ _ _ _ _ _ b.property C.enc C.auth
        (admits _ _ _ C u q _ _ fit.1 fit.2.1 fit.2.2.2.2.2.1 fit.2.2.2.2.2.2.1 fit.2.2.2.2.2.2.2)
        (admits _ _ _ C v p _ _ fit.2.2.1 fit.2.2.2.1 fit.2.2.2.2.1 fit.2.2.2.2.2.2.1 fit.2.2.2.2.2.2.2) _ hz⟩
    else b else b

theorem records (g : Scheme) (T n : ℕ) (C : Context g T n) (b : Books g)
    (p q rP rQ : W) (u v : Keys) (z : W × Ticket × Ticket)
    (eu : u.enc.length=g.cipher.keyLen) (au : u.auth.length=g.mac.keyLen)
    (ev : v.enc.length=g.cipher.keyLen) (av : v.auth.length=g.mac.keyLen)
    (hp : p.length≤T) (hq : q.length≤T) (np : rP.length=n) (nq : rQ.length=n)
    (hz : z∈(distribute g p q u v rP rQ).support) :
    (registered g T n C b p q rP rQ u v z).val=add b.val p q rP rQ u v z := by
  simp [registered,eu,au,ev,av,hp,hq,np,nq,hz]

noncomputable def issuance (g : Scheme) (T n : ℕ) (C : Context g T n) (w : W) (s : Store) (b : Books g) :=
  let base : PMF (W × Books g) := match fields 4 w with
    | some [rP,rQ,p,q] =>
      if rP.length=n ∧ rQ.length=n then match s.registry.lookup p,s.registry.lookup q with
        | some u,some v => (distribute g p q u v rP rQ).map (fun z =>
            (pairWord z.2.1 z.2.2 q rQ,registered g T n C b p q rP rQ u v z))
        | _,_ => PMF.pure ([],b)
      else PMF.pure ([],b)
    | _ => PMF.pure ([],b)
  base.map fun (out,book) => (event out,(trace s (encodeTuple [unary 3,w,out]),book))

def erase {g : Scheme} (r : Event × Host g) := (r.1,r.2.1)

theorem issuer (g : Scheme) (T n : ℕ) (C : Context g T n) (w : W) (s : Store) (b : Books g) :
    (issuance g T n C w s b).map erase=dispatchTTP g n w s := by
  unfold issuance dispatchTTP
  repeat' first | split | simp only [PMF.pure_map,PMF.map_comp,Function.comp_def,erase] | rfl
  all_goals grind

noncomputable def receive (g : Scheme) (n : ℕ) (s : Store) (b : Books g) (i : ℕ) (st : Session) (w : W) :=
  match st.phase with
  | .rightWait peer p q => match fields 2 w with
    | some [c,t] => cached g b.val s i st w peer p q ⟨c,t⟩
    | _ => PMF.pure (abort s i st w)
  | .leftWait p => match fields 4 w with
    | some [c,t,peer,q] => if q.length=n then cached g b.val s i st w peer p q ⟨c,t⟩ else PMF.pure (abort s i st w)
    | _ => PMF.pure (abort s i st w)
  | _ => deliverTo g n s i st w

theorem receives (g : Scheme) (n : ℕ) (s : Store) (b : Books g) (i : ℕ) (st : Session) (w : W) :
    receive g n s b i st w=deliverTo g n s i st w := by
  cases h : st.phase <;> simp [receive,h,deliverTo,hit g b.val b.property] <;> (repeat' split) <;> grind

noncomputable def route (g : Scheme) (n : ℕ) (s : Store) (b : Books g) (w : W) :=
  match fields 2 w with
  | some [idx,msg] => if idx=unary idx.length then match s.sessions[idx.length]? with
      | some st => receive g n s b idx.length st msg
      | none => PMF.pure (event [],s)
    else PMF.pure (event [],s)
  | _ => PMF.pure (event [],s)

noncomputable def step (g : Scheme) (T n : ℕ) (C : Context g T n) (q : Fin 7 × W) (h : Host g) :=
  let s := {h.1 with ticks:=h.1.ticks+1}
  if q.1=4 then issuance g T n C q.2 s h.2 else
    (if q.1=3 then route g n s h.2 q.2 else AKEOnlineDriver.step g n q h.1).map
      (fun z => (z.1,(z.2,h.2)))

theorem project (g : Scheme) (T n : ℕ) (C : Context g T n) (q : Fin 7 × W) (h : Host g) :
    (step g T n C q h).map erase=AKEOnlineDriver.step g n q h.1 := by
  by_cases t : q.1=4
  · simp [step,t,issuer,AKEOnlineDriver.step]
  by_cases d : q.1=3
  · simp [step,t,d,PMF.map_comp,erase,Function.comp_def,route,receives,AKEOnlineDriver.step] <;> exact PMF.map_id _
  · simp [step,t,d,PMF.map_comp,erase,Function.comp_def] <;> exact PMF.map_id _

noncomputable def driver (g : Scheme) (T n : ℕ) (C : Context g T n) : Driver (Host g) where
  init := PMF.pure ({},empty g)
  publicInput _ := []
  publicLog h := h.1.log
  exposure h := {honest:=h.1.honest,corrupt:=h.1.corrupt}
  clock h := h.1.ticks
  step := step g T n C

theorem game (g : Scheme) (n : ℕ) (A : Machine 7) (C : Context g A.time n) (pf : Partner) (ideal : Bool) (params : W) :
    experiment (driver g A.time n C) pf (uniformWord g.keyLen) static ideal A params =
      experiment (AKEOnlineDriver.driver g n) pf (uniformWord g.keyLen) static ideal A params := by
  have h := AKEGameProjection.whole (driver g A.time n C) (AKEOnlineDriver.driver g n) Prod.fst
    pf (uniformWord g.keyLen) static ideal A (encodeTuple [params,[]]) (({},empty g) : Host g) []
    (fun q _ h => project g A.time n C q h) (fun _ => ⟨rfl,rfl,rfl⟩)
  simpa [experiment,driver,AKEOnlineDriver.driver,PMF.map_comp,Function.comp_def] using congrArg (PMF.map Prod.fst) h

end Foundations.AKEJournalHost
