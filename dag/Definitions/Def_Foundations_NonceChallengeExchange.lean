import Definitions.Def_Foundations_NonceChallengeWire
import Definitions.Def_Foundations_NonceChallengeReply
import Definitions.Def_Foundations_NonceRouteAdaptive

namespace Foundations.NonceChallengeExchange
open SigabaNeo SigabaNeo.Tape.Prog Cslib Turing CSM NonceSealTape NonceRouteWorkspace NonceChallengeWire

def inv (p : NonceCipher.Params) (T : ℕ) (us : List W) :=
  us.length≤T ∧ ∀ w∈us,w.length=p.nonceLen

theorem fields (p : NonceCipher.Params) (T : ℕ) (key side : Bool) (us : List W) (q : W)
    (hq : q.length≤T) (hu : inv p T us) :
    let r := plan p T key side us q
    r.host.length≤2*T+2 ∧ r.flag.length≤1 ∧ r.message.length≤T ∧ inv p T r.history := by
  unfold plan
  dsimp only
  split
  next l r iv eq =>
    split
    next yes =>
      have e := (EtM.decodeArgs_some eq).2
      rw [←e] at hq
      simp [GGM.length_encodeTuple'] at hq
      obtain ⟨room,_,_,hlen,_⟩ := yes
      obtain ⟨_,hn⟩ := hu
      have nextInv : inv p T (iv::us) :=
        ⟨by simp;omega, by simpa using And.intro hlen hn⟩
      refine ⟨?_,by simp,?_,nextInv⟩
      · cases key <;> simp [GGM.length_encodeTuple'] <;> omega
      · cases side <;> simp <;> omega
    next => exact ⟨by simp,by simp,by simp,hu⟩
  next => exact ⟨by simp,by simp,by simp,hu⟩

def scale (p : NonceCipher.Params) (E : Cipher.Params) (T R e : ℕ) :=
  span p T+R+e+(Cipher.paramsWord E).length+1

noncomputable def reply (key : Bool) (E : Cipher.Params) (J : Impl Cipher.sig) (n : ℕ) :=
  if key then NonceChallengeReply.post E J n else NonceChallengeReply.directM n

noncomputable def answer (key : Bool) (E : Cipher.Params) (J : Impl Cipher.sig) (r : Request) (a : W) : PMF W :=
  if key then (Cipher.enc E J a r.message).map (NonceChallengeReply.publish r.flag)
  else PMF.pure (NonceChallengeReply.publish r.flag a)

theorem answer_length (key : Bool) (E : Cipher.Params) (J : Impl Cipher.sig) (r : Request) (a : W)
    (w : W) (hw : w∈(answer key E J r a).support) :
    w.length≤a.length+(J.machine Cipher.Alg.enc).time := by
  cases key
  · simp only [answer,Bool.false_eq_true,ite_false,PMF.mem_support_pure_iff] at hw
    subst w;unfold NonceChallengeReply.publish;split <;> simp
  · obtain ⟨c,hc,rfl⟩ := (PMF.mem_support_map_iff ..).mp hw
    have hh := ElGamalR.length_out1_le J Cipher.Alg.enc _ _ c hc
    unfold NonceChallengeReply.publish;split <;> simp <;> omega

theorem reply_law (key : Bool) (E : Cipher.Params) (J : Impl Cipher.sig) (n : ℕ) (r : Request) (a : W)
    (hp : (Cipher.paramsWord E).length≤n) (hk : a.length≤n) (hf : r.flag.length≤n)
    (hm : r.message.length≤n) (hz : (encodeTuple r.history).length≤n) (he : (J.machine Cipher.Alg.enc).time≤n) :
    (reply key E J n).run (MultiTapeTM.frame a ++ r.saved) =
      (answer key E J r a).map (fun w => encodeTuple [w,encodeTuple r.history]) := by
  cases key
  · simpa only [reply,answer,Bool.false_eq_true,ite_false,Request.saved,←encodeTuple_cons,PMF.pure_map] using
      NonceChallengeReply.direct_law n a r.flag r.message (encodeTuple r.history) hk hf hm hz
  · simpa only [reply,answer,ite_true,Request.saved,←encodeTuple_cons,PMF.map_comp,Function.comp_def] using
      NonceChallengeReply.law E J n a r.flag r.message (encodeTuple r.history) hp hk hf hm hz he

noncomputable def joint {σ : Type} (p : NonceCipher.Params) (E : Cipher.Params) (J : Impl Cipher.sig)
    (T R : ℕ) (key side : Bool) (O : Fin 1 × W → StateT σ PMF W)
    (q : Fin 1 × W) (s : List W × σ) : PMF (W × List W × σ) :=
  let r := plan p T key side s.1 q.2
  (O (0,r.host) s.2).bind fun (a,u) =>
    (answer key E J r (a.take R)).map fun w => (w,r.history,u)

noncomputable def handler (p : NonceCipher.Params) (E : Cipher.Params) (J : Impl Cipher.sig)
    (T R : ℕ) (key side : Bool) :=
  let n := scale p E T R (J.machine Cipher.Alg.enc).cost
  let C := carrier n
  let P := pre p T key side
  let S := reply key E J n
  ExchangeRoutine.routine C (ops:=1) 0 (padded P S) P S (pad_left ..) (pad_right ..) T R
    (4*nn C+4+P.cost+S.cost) false

theorem transaction {σ : Type} (O : Fin 1 × W → StateT σ PMF W)
    (p : NonceCipher.Params) (E : Cipher.Params) (J : Impl Cipher.sig)
    (T R : ℕ) (key side : Bool) (q : W) (us : List W) (hq : q.length≤T) (hu : inv p T us) :
    Relay.FwdRuns O (handler p E J T R key side) (Inline.layout q [] (encodeTuple us))
      (fun u => (joint p E J T R key side O (0,q) (us,u)).map
        fun z => (Inline.layout q z.1 (encodeTuple z.2.1),z.2.2)) := by
  let e := (J.machine Cipher.Alg.enc).cost
  let n := scale p E T R e
  let C := carrier n
  let P := pre p T key side
  let S := reply key E J n
  let B := 4*nn C+4+P.cost+S.cost
  let r := plan p T key side us q
  obtain ⟨hr,hf,hm,hv⟩ := fields p T key side us q hq hu
  change r.host.length≤_ at hr
  change r.flag.length≤_ at hf
  change r.message.length≤_ at hm
  change inv p T r.history at hv
  have hT : T+1≤n := by dsimp [n,scale,span];omega
  have hR : R≤n := by dsimp [n,scale];omega
  have he : (J.machine Cipher.Alg.enc).time≤n := (Machine.time_le_cost _).trans (by change e≤n;dsimp [n,scale];omega)
  have hp : (Cipher.paramsWord E).length≤n := by dsimp [n,scale];omega
  have hn : 4096*n≤nn C := by rw [show nn C=_ from width_eq n];omega
  have storage (xs : List W) (h : inv p T xs) : (encodeTuple xs).length≤n := by
    have hh := (NonceRouteMachine.storage _ _ h.2).le.trans (Nat.mul_le_mul_right _ h.1)
    dsimp [n,scale,span,NonceChallengeGate.capacity];omega
  have hst := storage us hu
  have hlog := storage r.history hv
  have hx : q.take (T+1)=q := List.take_of_length_le (by omega)
  have hlim : CommitQuery.limit C R=R := Nat.min_eq_left (by omega)
  let out := fun a : W => (answer key E J r (a.take R)).map fun w => (w,encodeTuple r.history)
  have step := NonceRouteExchange.step C O 0 (padded P S) P S (pad_left ..) (pad_right ..)
    T R B q (encodeTuple us) r.host r.saved (by omega) (by omega)
    (by dsimp [B];omega) (by have := Machine.time_le_cost P;dsimp [B];omega)
    (by have := Machine.time_le_cost S;dsimp [B];omega)
    (by simp [GGM.length_encodeTuple'] at hst
        simp [LocalRoutine.input,hx,GGM.length_encodeTuple',B];omega)
    (by simpa [LocalRoutine.input,hx,P,r] using NonceChallengeWire.law p T key side us q hq hu.1 hu.2)
    (by omega) (by simp [GGM.length_encodeTuple'] at hlog; simp [Request.saved,GGM.length_encodeTuple'];omega) out
    (by intro a; simpa only [S,out,hlim,PMF.map_comp,Function.comp_def] using
          reply_law key E J n r (a.take R) hp ((List.length_take_le ..).trans hR) (by omega) (by omega) hlog he)
    (by intro a z hz
        obtain ⟨w,hw,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
        have hh := answer_length _ _ _ _ _ w hw
        have ha := List.length_take_le R a
        exact ⟨by dsimp;omega,by dsimp;omega⟩)
  simpa only [handler,B,S,P,C,n,e,r,joint,out,PMF.map_bind,PMF.map_comp,Function.comp_def] using step

end Foundations.NonceChallengeExchange
