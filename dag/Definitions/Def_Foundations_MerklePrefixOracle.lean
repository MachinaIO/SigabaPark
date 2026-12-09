import Definitions.Def_Foundations_Yao_HostBatch
import Definitions.Def_Foundations_MerkleInternalKeys

/-! # Real oracle calls for Merkle internal-node prefixes
The attacker's path word stays on the input tape. For every public prefix
width, the routine copies that many runtime bits, adds a terminator and pads
to a common PRF input width. Each answer is framed on the accumulator tape.
The host state passes through all queries in order. -/
namespace Foundations.MerklePrefixOracle
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MRoutine ElGamalM
open Yao.HostPoint (ports base mid request post run_post)
open Yao.HostBatch (Ready stepB append append_base)
abbrev W := List Bool
def point (D J : ℕ) (q : W) := q.take (min J D) ++ true::List.replicate (D-min J D) false
def prep (D J l : ℕ) : Prog 6 :=
  .prim (.copy 5 0) ⨾ GlueP.mvL 3 5 (min J D) ⨾ .prim (.clear 5) ⨾
  NumberKit.emitW 3 (true::List.replicate (D-min J D) false) ⨾ frmN 4 3 (D+1) ⨾
  NumberKit.emitW 4 (List.replicate l true)
theorem length_point (D J : ℕ) (q : W) : (point D J q).length≤D+1 := by simp [point];omega
theorem prepLaw (D J l : ℕ) (q acc st : W) :
    (prep D J l).run (base q acc st)=mid q acc st (point D J q) l := by
  have h:=length_point D J q
  rw [prep,run_seq,run_prim,run_seq,GlueP.run_mvL (by decide : (3:Fin 6)≠5),run_seq,run_prim,
    run_seq,NumberKit.run_emitW,run_seq,run_frmN (by decide : (4:Fin 6)≠3) _ _ (by
      simpa [Prim.apply,base,Inline.layout,point] using h),NumberKit.run_emitW]
  funext j;fin_cases j <;> simp [Prim.apply,base,mid,Inline.layout,point,request]
theorem flags (D J l : ℕ) : (prep D J l).LoopFree ∧ (prep D J l).CoinFree :=
  ⟨⟨trivial,GlueP.lf_mvL ..,trivial,DHM.lf_emitW ..,lf_frmN ..,DHM.lf_emitW ..⟩,
    Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr ⟨GlueP.cf_mvL ..,
      Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr ⟨NumberKit.coinFree_emitW ..,
      Bool.and_eq_true_iff.mpr ⟨cf_frmN ..,NumberKit.coinFree_emitW ..⟩⟩⟩⟩⟩⟩
def cap (D l B : ℕ) := B+2*(D+1)+2*l+2
noncomputable def clock (D J l B : ℕ) :=
  (prep D J l).timeBoundT (fun _ => cap D l B)+ queryTime (D+1) l + (post l).timeBoundT (fun _ => cap D l B)
noncomputable def routine (D J l B : ℕ) : Relay.FwdRoutine 6 1 :=
  seqQ (.prog (prep D J l)) 0 ports (.prog (post l)) (clock D J l B)
def effect (D J l : ℕ) (s : Store 6) := Yao.HostBatch.effect (point D J (s 0)) l s
theorem step (D J l B : ℕ) :
    SRuns (routine D J l B).machine (clock D J l B) (Ready B) (effect D J l) := by
  intro s hs
  obtain ⟨q,acc,state,rfl,hq,ha,hs⟩ := hs
  let z:=point D J q
  have len:=length_point D J q
  let s := base q acc state
  let v := mid q acc state z l
  let L : Fin 6 → ℕ := fun _ => cap D l B
  have det (p : Prog 6) (hp : p.LoopFree) (hc : p.CoinFree) :
      SRuns (liftOps (ops' := 1) (XProg.compile (.prog p))) (p.timeBoundT L)
        (fun s => Fits s L) (fun s => pure (p.run s)) := by
    apply GGMRoutine.sruns_congr (SRuns.lift (ops' := 1) (srunsProg (.prog p) (wf_of_lf p hp) L))
    intro s _ σ O u
    simp [XProg.denote,ProbOracleComp.runWith_sample,ProbOracleComp.runWith_pure,
      denote_eq_run_of_coinFree _ hc]
  have hp := (det (prep D J l) (flags ..).1 (flags ..).2).mono le_rfl
    (P' := fun t => t = s) (by
      intro t ht; subst t; intro i; fin_cases i <;> simp [s,L,base,Inline.layout,cap] <;> omega)
  have hq' := (srunsQuery (0 : Fin 1) ports l (D+1) (fun _ => z)).mono le_rfl
    (P' := fun t => t = v) (by intro t ht; subst t; exact ⟨rfl,len,rfl,rfl⟩)
  have hpq := hp.seq hq' (by
    intro t ht out hout; subst t; rw [supp_pure hout]; exact prepLaw ..)
  have cf : (post l).CoinFree := by
    simpa [post,Prog.CoinFree,coinFreeB] using cf_frmN (1 : Fin 6) 3 l
  have hh := hpq.seq (det (post l) ⟨lf_frmN ..,trivial⟩ cf) (by
    intro t ht out hout; subst t
    obtain ⟨a,ha',hout⟩ := supp_bind hout
    rw [supp_pure ha',prepLaw] at hout
    obtain ⟨w,_,rfl⟩ := supp_map hout
    intro i; have hw := List.length_take_le l w
    fin_cases i <;> simp [L,mid,base,ports,tOut,Inline.layout,cap,request,MultiTapeTM.length_frame] <;> omega)
  apply (GGMRoutine.sruns_congr hh ?_) s rfl
  intro t ht σ O u; subst t
  simp only [ProbOracleComp.runWith_bind,ProbOracleComp.runWith_pure,PMF.pure_bind,prepLaw,
    ProbOracleComp.runWith_map,ProbOracleComp.runWith_query,PMF.bind_map,Function.comp_apply,
    effect,Yao.HostBatch.effect,Prod.map_apply]
  rw [← PMF.bind_pure_comp]
  apply Cslib.Probability.PMF.bind_congr_on_support
  intro r _
  rw [show (prep D J l).run s = v from prepLaw ..]
  change PMF.pure ((post l).run (Function.update v 3 (r.1.take l)),r.2) =
    PMF.pure (append s (r.1.take l),r.2)
  rw [run_post _ _ _ _ _ _ (List.length_take_le ..),append_base]


def effects (D l : ℕ) : List ℕ → Store 6 → ProbOracleComp (fun _ : Fin 1 × W => W) (Store 6)
  | [],s => pure s
  | j::js,s => effect D j l s >>= effects D l js
noncomputable def batch (D l B : ℕ) : List ℕ → Relay.FwdRoutine 6 1
  | [] => Yao.HostBatch.emptyR B
  | j::js =>
    let a:=routine D j l B
    let b:=batch D l (stepB B l) js
    fwdF (a.machine.seq b.machine) (a.time+b.time)
theorem runs (D l : ℕ) (js : List ℕ) (B : ℕ) :
    SRuns (batch D l B js).machine (batch D l B js).time (Ready B) (effects D l js) := by
  induction js generalizing B with
  | nil => exact Yao.HostBatch.runs l [] B
  | cons j js ih =>
    exact (step D j l B).seq (ih (stepB B l)) (fun s hs t ht => Yao.HostBatch.next hs ht)
def widths (w d : ℕ) := (List.range (d-1)).map fun j => (j+1)*w
theorem actual {σ : Type} (O : Fin 1 × W → StateT σ PMF W) (w d l B : ℕ)
    (q acc st : W) (hq : q.length≤B) (ha : acc.length≤B) (hs : st.length≤B) :
    Relay.FwdRuns O (batch (d*w) l B (widths w d)) (base q acc st) fun u =>
      ProbOracleComp.runWith O (effects (d*w) l (widths w d) (base q acc st)) u := by
  exact fwdRuns_of_sruns O _ _ (runs (d*w) l (widths w d) B) (base q acc st) ⟨q,acc,st,rfl,hq,ha,hs⟩
def answers (D l : ℕ) (h : W → W) (js : List ℕ) (q : W) :=
  encodeTuple (js.map fun j => (h (point D j q)).take l)
theorem point_width (D J : ℕ) (q : W) (hq : D≤q.length) : (point D J q).length=D+1 := by
  simp [point];omega
theorem fixed (D l : ℕ) (h : W → W) (js : List ℕ) (q acc st : W) (hq : D≤q.length) :
    ProbOracleComp.runWith (PRF.evalOracle (D+1) (fun x => PMF.pure (h x)))
      (effects D l js (base q acc st)) ()=PMF.pure (base q (acc++answers D l h js q) st,()) := by
  induction js generalizing acc with
  | nil => simp [effects,answers,ProbOracleComp.runWith_pure,encodeTuple_nil]
  | cons j js ih =>
    simp only [effects,effect,Yao.HostBatch.effect,ProbOracleComp.runWith_bind,ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_query,show (base q acc st) 0=q from rfl,PRF.evalOracle,point_width D j q hq,
      ite_true,PMF.pure_map,PMF.pure_bind,Prod.map_apply,id_eq,append_base,ih]
    simp [answers,encodeTuple_cons,List.append_assoc]
end Foundations.MerklePrefixOracle
