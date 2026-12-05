import Definitions.Def_Foundations_AKEOnlineTicketSigner
import Definitions.Def_Foundations_AKETicketRecipientPort
import Definitions.Def_Foundations_NonceRouteHandler
import Definitions.Def_Foundations_NonceRouteCost

/-! One selected-recipient transaction calls the external CPA port and authenticates
the returned ciphertext using the recipient MAC machine and its runtime key. -/
namespace Foundations.AKEOnlineTicketExchange
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing AKEPartner AKEOnlineTickets AKETicketCPA
open ShamirRoot Yao.PrepWriter Cascade.PacketRoute CSM NonceRouteWorkspace

def request (g : Scheme) (protect : Bool) (B : ℕ) :=
  tuple [tuple [field B 2,if protect then lit (dummy g) else field B 2],field B 1]

noncomputable def prep (g : Scheme) (protect : Bool) (B : ℕ) := route B [1,2] (request g protect B)

theorem prepare (g : Scheme) (protect : Bool) (B : ℕ) (k saved : W)
    (fit : (encodeTuple [saved,k]).length≤B) :
    (prep g protect B).M.run (encodeTuple [saved,k])=PMF.pure
      (encodeTuple [encodeTuple [k,if protect then dummy g else k],saved]) := by
  rw [prep,route_run _ _ _ _ (by unfold GlueP.Reserved;decide) (by decide) (by decide) rfl fit]
  have h (w : W) (hw : w∈[saved,k]) := List.take_of_length_le ((field_len _ _ hw).trans fit)
  cases protect <;> simp (config:={decide:=true}) [request,value_tuple,field,slice,lit,env,Yao.PrepWriter.port,
    GlueP.ld,GlueP.updApp,h k (by simp),h saved (by simp)]

noncomputable def handler (g : Scheme) (protect : Bool) (B : ℕ) :=
  let C := carrier (B+1)
  let p := (prep g protect B).M
  let s := (AKEOnlineTicketSigner.machine g B).M
  ExchangeRoutine.routine C (ops:=1) 0 (padded p s) p s (pad_left ..) (pad_right ..)
    B (g.E.machine Cipher.Alg.enc).time (4*nn C+4+p.cost+s.cost) false

def saved (auth peer rp rq st : W) := encodeTuple [auth,peer,rp,rq,st]

theorem run (g : Scheme) (protect : Bool) (B : ℕ) (O : LR) (k auth peer rp rq st : W)
    (fit : (encodeTuple [saved auth peer rp rq st,k]).length≤B)
    (bound : (g.E.machine Cipher.Alg.enc).time≤B)
    (sign : (g.M.machine MAC.Alg.sign).time≤B)
    (room : 2*(g.E.machine Cipher.Alg.enc).time+1+(saved auth peer rp rq st).length≤B)
    (key : k.length=g.keyLen)
    (reply : ∀ r∈(O (0,encodeTuple [k,if protect then dummy g else k]) ()).support,
      r.1.length≤(g.E.machine Cipher.Alg.enc).time) :
    Relay.FwdRuns O (handler g protect B) (Inline.layout k [] (saved auth peer rp rq st))
      (fun u => (AKETicketRecipientPort.external g O protect auth k peer rp rq).map fun t =>
        (Inline.layout k (encodeTuple [t.cipher,t.tag]) st,u)) := by
  let C := carrier (B+1)
  let p := (prep g protect B).M
  let s := (AKEOnlineTicketSigner.machine g B).M
  let R := (g.E.machine Cipher.Alg.enc).time
  let ss := saved auth peer rp rq st
  let req := encodeTuple [k,if protect then dummy g else k]
  let out := fun a : W => (MAC.sign g.mac g.M auth (message peer rp rq (a.take R))).map fun t =>
    (encodeTuple [a.take R,t],st)
  have wid : 4096*(B+1) ≤ nn C := by dsimp [C];rw [width_eq];omega
  have hs : ss.length≤B := (field_len [ss,k] ss (by simp)).trans fit
  have hk : k.length≤B := (field_len [ss,k] k (by simp)).trans fit
  have tr : k.take (B+1)=k := List.take_of_length_le (by omega)
  have lim : CommitQuery.limit C R=R := Nat.min_eq_left (by dsimp [R];omega)
  have pst : st.length≤B := (field_len _ st (by simp : st∈[auth,peer,rp,rq,st])).trans hs
  have result := NonceRouteExchange.step C O 0 (padded p s) p s (pad_left ..) (pad_right ..)
    B R (4*nn C+4+p.cost+s.cost) k ss req ss (by omega) (by omega) (by omega)
    (by have := p.time_le_cost;omega) (by have := s.time_le_cost;omega)
    (by simpa [LocalRoutine.input,tr] using fit.trans (by omega))
    (by simpa [LocalRoutine.input,tr,p,req] using prepare g protect B k ss fit)
    (by cases protect <;> simp [req,dummy,GGM.length_encodeTuple'] <;> omega)
    (by omega) out (by
      intro a
      have h : (encodeTuple ((a.take R)::[auth,peer,rp,rq,st])).length≤B := by
        rw [encodeTuple_cons,List.length_append,MultiTapeTM.length_frame]
        have := List.length_take_le R a
        change 2*R+1+(encodeTuple [auth,peer,rp,rq,st]).length≤B at room
        omega
      simpa only [s,ss,saved,lim,←encodeTuple_cons,out,PMF.map_comp,Function.comp_def] using
        AKEOnlineTicketSigner.run g B (a.take R) auth peer rp rq st h)
    (by intro a r hr
        obtain ⟨tag,htag,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
        have ht := (ElGamalR.length_out1_le g.M MAC.Alg.sign _ _ tag htag).trans sign
        have hc := (List.length_take_le R a).trans bound
        simp [GGM.length_encodeTuple'];omega)
  convert result using 1 <;> try rfl
  funext u
  cases u
  simp only [AKETicketRecipientPort.external,PMF.map_bind]
  apply Probability.PMF.bind_congr_on_support
  intro y hy
  have ht : y.1.take R=y.1 := List.take_of_length_le (reply y hy)
  simp only [out,ht,PMF.map_comp,Function.comp_def]
theorem genuine_port (g : Scheme) (u : Keys) (b protect : Bool) (B : ℕ) (k peer rp rq st : W)
    (fit : (encodeTuple [saved u.auth peer rp rq st,k]).length≤B)
    (bound : (g.E.machine Cipher.Alg.enc).time≤B) (sign : (g.M.machine MAC.Alg.sign).time≤B)
    (room : 2*(g.E.machine Cipher.Alg.enc).time+1+(saved u.auth peer rp rq st).length≤B)
    (key : k.length=g.keyLen) (dom : g.keyLen∈g.cipher.msgLens) :
    Relay.FwdRuns (oracle g u b) (handler g protect B) (Inline.layout k [] (saved u.auth peer rp rq st))
      (fun v => (issue g u (if b && protect then dummy g else k) peer rp rq).map fun t =>
        (Inline.layout k (encodeTuple [t.cipher,t.tag]) st,v)) := by
  rw [← AKETicketRecipientPort.external_law g u b protect k peer rp rq key dom]
  apply run g protect B (oracle g u b) k u.auth peer rp rq st fit bound sign room key
  intro r hr
  unfold oracle CPACipher.cpaOracle at hr
  split at hr
  next m _ =>
    obtain ⟨c,hc,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
    exact ElGamalR.length_out1_le g.E Cipher.Alg.enc _ _ c hc
  next _ =>
    rw [PMF.mem_support_pure_iff] at hr
    subst r
    exact Nat.zero_le _

open MerkleBounds
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

theorem resources : ∃ K e : ℕ, ∀ (g : Scheme) (protect : Bool) (B : ℕ),
    let R := handler g protect B
    R.time + Fintype.card R.State ≤
      K*(B+g.keyLen+(MAC.paramsWord g.mac).length+(g.M.machine MAC.Alg.sign).cost+1)^e := by
  let I := Scheme × Bool × ℕ
  let z := fun i : I => i.2.2+i.1.keyLen+(MAC.paramsWord i.1.mac).length+(i.1.M.machine MAC.Alg.sign).cost
  have hb : Poly z (fun i => i.2.2) := linear (by intro; dsimp [z];omega)
  have hkey : Poly z (fun i => i.1.keyLen) := linear (by intro; dsimp [z];omega)
  have hw : Poly z (fun i => (MAC.paramsWord i.1.mac).length) := linear (by intro; dsimp [z];omega)
  have hm : Poly z (fun i => (i.1.M.machine MAC.Alg.sign).cost) := linear (by intro; dsimp [z];omega)
  let p := fun i : I => (prep i.1 i.2.1 i.2.2).M
  let s := fun i : I => (AKEOnlineTicketSigner.machine i.1 i.2.2).M
  have branch : Poly z (fun i => (if i.2.1 then lit (dummy i.1) else field i.2.2 2).bound) := by
    apply ((hkey.add (const 1)).add (((const 10).mul hb).add (const 10))).of_le
    intro i;cases h : i.2.1 <;> simp [h,lit,dummy,field,slice];all_goals omega
  have hp : Poly z (fun i => (p i).cost) := by
    apply Poly.of_le (z:=z) _ (fun (i : I) => (prep i.1 i.2.1 i.2.2).cost)
    simp only [prep,route,request,tuple,framed,cat,lit,field,slice,List.length_cons,List.length_nil] at branch ⊢
    with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow
  obtain ⟨k,e,hh⟩ := AKEOnlineTicketSigner.cost_poly
  have hs : Poly z (fun i => (s i).cost) :=
    ((const k).mul ((((hb.add hw).add hm).add (const 1)).pow e)).of_le (fun i => hh _ _)
  let W := fun i : I => nn (carrier (i.2.2+1))
  have hW : Poly z W := ((const (nn (carrier 0))).add ((const 4096).mul (hb.add (const 1)))).of_le
    (fun i => le_of_eq (width_eq _))
  let Y := fun i : I => 4*W i+4+(p i).cost+(s i).cost+i.2.2
  have hY : Poly z Y := (((((const 4).mul hW).add (const 4)).add hp).add hs).add hb
  have hR (i : I) : let R := handler i.1 i.2.1 i.2.2
                    R.time+Fintype.card R.State ≤ 2000000*(Y i)^2 := by
    let C := carrier (i.2.2+1)
    have H := RedJointCost.exchange C (ops:=1) 0 (padded (p i) (s i)) _ _ (pad_left ..) (pad_right ..)
      i.2.2 (i.1.E.machine Cipher.Alg.enc).time (4*nn C+4+(p i).cost+(s i).cost) (Y i) false
    have HC : nn C=W i := rfl
    obtain ⟨a,b⟩ := H (by dsimp [Y];omega) (by dsimp [Y];omega) (by dsimp [Y];omega)
      (by dsimp [Y];omega) (by dsimp [Y];omega) (by dsimp [Y];omega)
    exact (Nat.add_le_add a b).trans_eq (by ring)
  obtain ⟨K,D,h⟩ := ((const 2000000).mul (hY.pow 2)).of_le hR
  exact ⟨K,D,fun g pr B => h (g,pr,B)⟩

end Foundations.AKEOnlineTicketExchange
