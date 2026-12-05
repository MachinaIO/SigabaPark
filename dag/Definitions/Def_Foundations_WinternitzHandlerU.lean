import Definitions.Def_Foundations_WinternitzAnswerU
import Definitions.Def_Foundations_WinternitzRouteU

/-! # The closed encoder-backed machine for both Winternitz oracle channels -/
namespace Foundations.WinternitzHandlerU
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open Foundations.Winternitz Foundations.WinternitzR Foundations.GlueP Foundations.GGMHM Foundations.ElGamalM

def cap (p : Params) := 20*(stLenW p+p.chains*(2*p.iters+1)+wordsLen p+p.msgLen+1)

def fresh (p : Params) : Prog 42 :=
  .prim (.copy 10 2) ⨾ .prim (.copy 4 31) ⨾ putW 5 [true] ⨾ frmL 11 (cap p) [3,4,10,5] ⨾
    WinternitzRead.dispatch 31 (fun j => WinternitzAnswerU.emit p j (cap p)) 0 (p.chains*p.iters)

theorem lf_fresh (p : Params) : (fresh p).LoopFree :=
  ⟨trivial,trivial,loopFree_putW ..,lf_frmL ..,WinternitzRead.lf_dispatch _ _ (fun _ => WinternitzAnswerU.lf_emit ..) ..⟩
theorem cf_fresh (p : Params) : (fresh p).CoinFree := by
  have h := coinFree_putW (5 : Fin 42) [true]
  have h' := cf_frmL 11 (cap p) [3,4,10,5]
  have hd := WinternitzRead.cf_dispatch 31 _ (fun j => WinternitzAnswerU.cf_emit p j (cap p)) 0 (p.chains*p.iters)
  simp only [CoinFree] at *
  simp [fresh,coinFreeB,h,h',hd]

def changed (s : LamportR.St) : LamportR.St := (s.1,s.2.1,s.2.2.1,true)
theorem inv_changed (p : Params) (s : LamportR.St) (h : InvW p s) : InvW p (changed s) :=
  ⟨h.adv,h.pos,h.keys,h.words⟩

theorem fresh_run (p : Params) (P : List Bool → List ℕ) (hr : IntoRange p.msgLen p.iters p.chains P)
    (v : LamportR.St) (hv : InvW p v) (m : List Bool) (hm : m.length=p.msgLen) (s : Store 42)
    (h1 : s 1=countsWord (P m)) (h2 : s 2=encodeTuple v.2.2.1) (h3 : s 3=v.1)
    (h31 : s 31=unary v.2.1) (he : ∀ i : Fin 42,i∈[8,11,12,13,30,39,41] → s i=[]) :
    run (fresh p) s 41=encodeTuple [simAnsT p P v.2.1 v.2.2.1 m,LamportR.encSt (changed v)] := by
  let t := Function.update (Function.update (Function.update s 10 (s 2)) 4 (s 31)) 5 [true]
  let u := Function.update (clrL t [3,4,10,5]) 11 (LamportR.encSt (changed v))
  have hs := length_encSt_le p v hv
  have hlen := hs
  rw [LamportR.length_encSt] at hlen
  have ht : run (frmL 11 (cap p) [3,4,10,5]) t=u := by
    rw [run_frmL_full _ _ _ _ (by decide) (by decide) (by
      intro i hi;simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl|rfl|rfl|rfl <;> simp [t,h2,h3,h31,cap,unary] <;> omega)]
    simp (disch := decide) [t,u,he,changed,LamportR.encSt,h2,h3,h31,unary]
  rw [fresh,run_seq,run_prim,run_seq,run_prim,run_seq,run_putW]
  change run (frmL 11 (cap p) [3,4,10,5] ⨾ _) t 41=_
  rw [run_seq,ht,WinternitzRead.dispatch_run _ _ _ _ v.2.1 _ hv.pos (by simp [u,t,clrL,h31]),Nat.zero_add]
  apply WinternitzAnswerU.emit_run p P _ _ _ _ m _ (hr m hm).1 (fun c hc => le_of_mem_P p P hr hm hc)
    hv.keys hv.words
  all_goals first | simp (disch := decide) [u,t,clrL,he,h1,h2] | skip
  all_goals first | exact (length_encSt_le p (changed v) (inv_changed p v hv)).trans (by unfold cap;omega) |
    unfold cap wordsLen;omega

def preserve (p : Params) (answerTape : Fin 42) := frmL 41 (cap p) [answerTape,9]
def chooseP (p : Params) : Prog 42 :=
  .ifBlank 6 (preserve p 8) (.ifBit 6 (.ifBit 5 (preserve p 8) (fresh p)) (preserve p 3))
def coreP (p : Params) : Prog 42 :=
  .prim (.copy 14 9) ⨾ rdL 14 39 (cap p) [3,31,2,5] ⨾ chooseP p

theorem lf_core (p : Params) : (coreP p).LoopFree :=
  ⟨trivial,lf_rdL ..,lf_frmL ..,⟨⟨lf_frmL ..,lf_fresh ..⟩,lf_frmL ..⟩⟩
theorem cf_core (p : Params) : (coreP p).CoinFree := by
  have h := cf_fresh p
  have a := cf_rdL (14 : Fin 42) 39 (cap p) [3,31,2,5]
  have b := cf_frmL 41 (cap p) [8,9]
  have c := cf_frmL 41 (cap p) [3,9]
  simp only [CoinFree] at *
  simp [coreP,chooseP,preserve,coinFreeB,h,a,b,c]

noncomputable def postM (p : Params) := parseM [1,9,6] (coreP p) (cap p) (cap p)

set_option maxHeartbeats 1700000 in
theorem post_run (p : Params) (P : List Bool → List ℕ) (hr : IntoRange p.msgLen p.iters p.chains P)
    (o : Fin 2) (q : List Bool) (v : LamportR.St) (hv : InvW p v) :
    let m := WinternitzRouteU.msg p o q
    let tag := WinternitzRouteU.tag p o q
    (postM p).run (encodeTuple [countsWord (P m),LamportR.encSt v,tag]) =
      ((jointOW p P (o,q) v).map fun r => encodeTuple [r.1,LamportR.encSt r.2]) := by
  let m := WinternitzRouteU.msg p o q
  let tag := WinternitzRouteU.tag p o q
  let es := LamportR.encSt v
  let ws := [countsWord (P m),es,tag]
  let s := ld ([1,9,6] : List (Fin 42)) ws
  let a := Function.update s 14 es
  let vs := LamportTapeHandler.words v
  let t := Function.update (updApp a [3,31,2,5] vs) 14 []
  have hm : m.length=p.msgLen := by unfold m WinternitzRouteU.msg;split <;> simp_all [unary]
  have hs := length_encSt_le p v hv
  have hc := countsWord_le_range hr m hm
  have htag : tag.length≤1 := by unfold tag WinternitzRouteU.tag;split_ifs <;> simp
  have hh : (encodeTuple ws).length<cap p := by simp [ws,PRFMAC.length_three,es,cap];omega
  have hrd : run (rdL 14 39 (cap p) [3,31,2,5]) a=t := by
    apply run_rdL (by decide) _ _ vs [] _ rfl (by decide) (by decide) (fun x hx =>
      (LamportTapeHandler.component_le _ _ hx).trans_lt (show (encodeTuple vs).length<cap p by
        change (LamportR.encSt v).length<_;unfold cap;omega)) _ (by rfl)
    simp [a,es,vs,LamportR.encSt,LamportTapeHandler.words,unary]
  change (postM p).run (encodeTuple ws)=_
  rw [postM,run_parseM _ (by unfold Reserved;decide) _ (lf_core p) (cf_core p) _ _ ws rfl
    (fun z hz => (LamportTapeHandler.component_le _ _ hz).trans_lt hh) hh.le,coreP,run_seq,run_prim,run_seq]
  change PMF.pure (run (chooseP p) (run (rdL 14 39 (cap p) [3,31,2,5]) a) 41)=_
  rw [hrd]
  have h6 : t 6=tag := by rfl
  have h5 : t 5=[v.2.2.2] := by rfl
  have h3 : t 3=v.1 := by rfl
  have h9 : t 9=es := by rfl
  have hi (i : Fin 42) (hi : i∈[3,8]) :
      run (preserve p i) t 41=encodeTuple [t i,es] := by
    rw [preserve,run_frmL _ _ _ _ (by rcases (show i=3 ∨ i=8 by simpa using hi) with rfl|rfl <;> decide) (by rcases (show i=3 ∨ i=8 by simpa using hi) with rfl|rfl <;> decide) (by
      intro k hk;simp only [List.mem_cons,List.not_mem_nil,or_false] at hi hk
      rcases hk with rfl|rfl
      · rcases hi with rfl|rfl
        · rw [h3];have := hv.adv;unfold cap stLenW;omega
        · change 0≤_;omega
      · rw [h9];change (LamportR.encSt v).length≤_;unfold cap;omega)]
    simp [h9,show t 41=[] from rfl]
  have h8 : t 8=[] := by rfl
  unfold jointOW
  by_cases ho : o=1
  · by_cases hq : q=[] <;> simp [chooseP,run_ifBlank,run_ifBit,h6,tag,WinternitzRouteU.tag,ho,hq,hd,hi,h8,h3,es,PMF.pure_map]
  · by_cases hq : q.length=p.msgLen
    · have hm' : m=q := by simp [m,WinternitzRouteU.msg,ho,hq]
      have hmQ : Signature.IsMsg (sigParams p) q := isMsg_sigParams.mpr hq
      cases hb : v.2.2.2
      · simp only [ho,ite_false,hmQ,hb,and_self,ite_true,PMF.pure_map]
        rw [chooseP,run_ifBlank,if_neg (by simp [h6,tag,WinternitzRouteU.tag,ho,hq]),run_ifBit,
          if_pos (by simp [h6,tag,WinternitzRouteU.tag,ho,hq,hd]),run_ifBit,if_neg (by simp [h5,hb,hd])]
        apply congrArg PMF.pure
        apply fresh_run p P hr v hv q hq t
        · change countsWord (P m)=_;rw [hm']
        all_goals first | rfl | skip
        intro i hi
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
        rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
      · simp [chooseP,run_ifBlank,run_ifBit,h6,h5,tag,WinternitzRouteU.tag,ho,hq,hb,hmQ,hd,hi,h8,es,PMF.pure_map]
    · have hmQ : ¬ Signature.IsMsg (sigParams p) q := fun h => hq (isMsg_sigParams.mp h)
      simp [chooseP,run_ifBlank,h6,tag,WinternitzRouteU.tag,ho,hq,hmQ,hi,h8,es,PMF.pure_map]

def carryL (p : Params) := 2*p.msgLen+2*stLenW p+5
noncomputable def machine (p : Params) (E : Machine) (o : Fin 2) :=
  (WinternitzRouteU.machine p o).andThenLin ((Carry.onFirst E (carryL p)).andThenLin (postM p))

theorem machine_run (p : Params) (P : List Bool → List ℕ) (E : Machine) (hE : EncoderLaw p P E)
    (hr : IntoRange p.msgLen p.iters p.chains P) (o : Fin 2) (q : List Bool)
    (v : LamportR.St) (hv : InvW p v) (hq : q.length≤p.msgLen+1) :
    (machine p E o).run (encodeTuple [q,LamportR.encSt v]) =
      (jointOW p P (o,q) v).map fun r => encodeTuple [r.1,LamportR.encSt r.2] := by
  let m := WinternitzRouteU.msg p o q
  let tag := WinternitzRouteU.tag p o q
  let es := LamportR.encSt v
  have hs := length_encSt_le p v hv
  have hm : m.length=p.msgLen := by unfold m WinternitzRouteU.msg;split <;> simp_all [unary]
  have ht : tag.length≤1 := by unfold tag WinternitzRouteU.tag;split_ifs <;> simp
  rw [machine,Machine.run_andThenLin,WinternitzRouteU.run_front p o q _ hq hs,PMF.pure_bind,Machine.run_andThenLin]
  change ((Carry.onFirst E _).run (MultiTapeTM.frame m++encodeTuple [es,tag])).bind _=_
  rw [run_encoder_with_state hE m _ hm _ (by simp [carryL,PRFMAC.length_two,es,hm];omega),PMF.pure_bind]
  exact post_run p P hr o q v hv

theorem take_joint (p : Params) (P : List Bool → List ℕ) (o : Fin 2) (q : List Bool) (v : LamportR.St) :
    jointOW p P (o,q.take (p.msgLen+1)) v=jointOW p P (o,q) v := by
  by_cases h : q.length≤p.msgLen+1
  · rw [List.take_of_length_le h]
  · have hv : ¬Signature.IsMsg (sigParams p) q := fun h' => h (by rw [isMsg_sigParams.mp h'];omega)
    have hq : (q.take (p.msgLen+1)).length=p.msgLen+1 := by rw [List.length_take,Nat.min_eq_left (by omega)]
    have hv' : ¬Signature.IsMsg (sigParams p) (q.take (p.msgLen+1)) := by
      rw [isMsg_sigParams,hq];omega
    have hne : q≠[] := by intro e;simp [e] at h
    have hne' : q.take (p.msgLen+1)≠[] := by intro e;rw [e] at hq;simp at hq
    simp [jointOW,hne,hne',hv,hv']

def postCount (p : Params) :=
  let b := cap p
  let w := 2*(5*b+2)+1
  let f := 4+(4*(5*b+2)+1)+(p.chains*p.iters+1)*(WinternitzAnswerU.emitCost p b+2)
  1+(4*(8*b+2)+1)+(3+w+w+w+f)

theorem post_count (p : Params) : pcount (coreP p) ≤ postCount p := by
  have h := WinternitzRead.count_dispatch 31 _ 0 (p.chains*p.iters) (WinternitzAnswerU.emitCost p (cap p))
    (fun j _ _ => WinternitzAnswerU.count_emit p j (cap p))
  simp only [coreP,chooseP,preserve,fresh,pcount,pcount_putW,pcount_frmL,pcount_rdL,postCount,
    List.length_nil,List.length_cons];omega

def postCost (p : Params) := KM*(cap p+3*(8*cap p+2)+postCount p+2)^2
theorem post_cost (p : Params) : (postM p).cost  ≤ postCost p := by
  apply (cost_parseM_le _ (lf_core p) _ _).trans
  unfold postCost
  simp only [List.length_cons,List.length_nil];gcongr;exact post_count p

def factor (p : Params) := 500000*WinternitzRouteU.factor p*(500000*(4*carryL p+15921400)*postCost p)
theorem cost (p : Params) (E : Machine) (o : Fin 2) :
    (machine p E o).cost ≤ factor p*E.cost := by
  have h := (Machine.cost_andThenLin_le_mul ..).trans (Nat.mul_le_mul
    (Nat.mul_le_mul_left 500000 (cost_encoder_with_state E (carryL p))) (post_cost p))
  apply (Machine.cost_andThenLin_le_mul ..).trans
  apply (Nat.mul_le_mul (Nat.mul_le_mul_left 500000 (WinternitzRouteU.cost p o)) h).trans (le_of_eq ?_)
  unfold factor;ring

end Foundations.WinternitzHandlerU
