import Definitions.Def_Foundations_Yao_HostPoint
import Definitions.Def_Foundations_Impl_GGM_RoutineMach

/-! A fixed-tape host-query batch for all gate/row/side positions. It issues
eight bounded reads per gate, appends their framed prefixes in order, and
leaves both the adversary's query and the one-shot state intact. -/

namespace Foundations.Yao.HostBatch
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MRoutine ElGamalM HostPoint

def Ready (B : ℕ) (s : Store 6) : Prop :=
  ∃ q acc state : List Bool, s = base q acc state ∧ q.length ≤ B ∧ acc.length ≤ B ∧ state.length ≤ B

def append (s : Store 6) (w : List Bool) := Function.update s (1 : Fin 6) (s 1 ++ MultiTapeTM.frame w)

theorem append_base (q acc state w : List Bool) :
    append (base q acc state) w = base q (acc ++ MultiTapeTM.frame w) state := by
  funext i; fin_cases i <;> simp [append,base,Inline.layout]

def effect (z : List Bool) (l : ℕ) (s : Store 6) :
    ProbOracleComp (fun _ : Fin 1 × List Bool => List Bool) (Store 6) :=
  (fun w : List Bool => append s (w.take l)) <$> ProbOracleComp.query (0,z)

theorem step (z : List Bool) (l B : ℕ) :
    SRuns (routine z l B).machine (clock z l B) (Ready B) (effect z l) := by
  intro s hs
  obtain ⟨q,acc,state,rfl,hq,ha,hs⟩ := hs
  let s := base q acc state
  let v := mid q acc state z l
  let L : Fin 6 → ℕ := fun _ => cap z l B
  have det (p : Prog 6) (hp : p.LoopFree) (hc : p.CoinFree) :
      SRuns (liftOps (ops' := 1) (XProg.compile (.prog p))) (p.timeBoundT L)
        (fun s => Fits s L) (fun s => pure (p.run s)) := by
    apply GGMRoutine.sruns_congr (SRuns.lift (ops' := 1) (srunsProg (.prog p) (wf_of_lf p hp) L))
    intro s _ σ O u
    simp [XProg.denote,ProbOracleComp.runWith_sample,ProbOracleComp.runWith_pure,
      denote_eq_run_of_coinFree _ hc]
  have hp := (det (pre z l) (DHM.lf_emitW ..) (NumberKit.coinFree_emitW ..)).mono le_rfl
    (P' := fun t => t = s) (by
      intro t ht; subst t; intro i; fin_cases i <;> simp [s,L,base,Inline.layout,cap] <;> omega)
  have hq' := (srunsQuery (0 : Fin 1) ports l z.length (fun _ => z)).mono le_rfl
    (P' := fun t => t = v) (by intro t ht; subst t; exact ⟨rfl,le_rfl,rfl,rfl⟩)
  have hpq := hp.seq hq' (by
    intro t ht out hout; subst t; rw [supp_pure hout]; exact run_pre ..)
  have cf : (post l).CoinFree := by
    simpa [post,Prog.CoinFree,coinFreeB] using cf_frmN (1 : Fin 6) 3 l
  have hh := hpq.seq (det (post l) ⟨lf_frmN ..,trivial⟩ cf) (by
    intro t ht out hout; subst t
    obtain ⟨a,ha',hout⟩ := supp_bind hout
    rw [supp_pure ha',run_pre] at hout
    obtain ⟨w,_,rfl⟩ := supp_map hout
    intro i; have hw := List.length_take_le l w
    fin_cases i <;> simp [L,mid,base,ports,tOut,Inline.layout,cap,request,MultiTapeTM.length_frame] <;> omega)
  apply (GGMRoutine.sruns_congr hh ?_) s rfl
  intro t ht σ O u; subst t
  simp only [ProbOracleComp.runWith_bind,ProbOracleComp.runWith_pure,PMF.pure_bind,run_pre,
    ProbOracleComp.runWith_map,ProbOracleComp.runWith_query,PMF.bind_map,Function.comp_apply,
    effect,Prod.map_apply]
  rw [← PMF.bind_pure_comp]
  apply Cslib.Probability.PMF.bind_congr_on_support
  intro r _
  rw [show (pre z l).run s = v from run_pre ..]
  change PMF.pure ((post l).run (Function.update v 3 (r.1.take l)),r.2) =
    PMF.pure (append s (r.1.take l),r.2)
  rw [run_post _ _ _ _ _ _ (List.length_take_le ..),append_base]

def stepB (B l : ℕ) := B + (2*l+1)

theorem next {s t : Store 6} {B l : ℕ} {z : List Bool} (hs : Ready B s)
    (ht : Supp (effect z l s) t) : Ready (stepB B l) t := by
  obtain ⟨q,acc,state,rfl,hq,ha,hs⟩ := hs
  obtain ⟨w,_,rfl⟩ := supp_map ht
  refine ⟨q,_,state,append_base ..,?_,?_,?_⟩ <;> simp [stepB,MultiTapeTM.length_frame] <;> omega

def points (ι g : ℕ) : List (List Bool) :=
  (List.range g).flatMap fun j => [pt ι j false false false,pt ι j false false true,
    pt ι j false true false,pt ι j false true true,pt ι j true false false,pt ι j true false true,
    pt ι j true true false,pt ι j true true true]

theorem points_length (ι g : ℕ) : (points ι g).length = 8*g := by
  induction g with
  | zero => rfl
  | succ g ih => simp [points,List.range_succ,List.flatMap_append] at *; omega

noncomputable def emptyR (B : ℕ) : Relay.FwdRoutine 6 1 :=
  fwdF (liftOps (ops' := 1) (XProg.compile (.prog (Prog.nop (0 : Fin 6)))))
    ((Prog.nop (0 : Fin 6)).timeBoundT (fun _ => B))

noncomputable def batch (l B : ℕ) : List (List Bool) → Relay.FwdRoutine 6 1
  | [] => emptyR B
  | z::zs =>
    let a := routine z l B
    let b := batch l (stepB B l) zs
    fwdF (a.machine.seq b.machine) (a.time+b.time)

def effects (l : ℕ) : List (List Bool) → Store 6 →
    ProbOracleComp (fun _ : Fin 1 × List Bool => List Bool) (Store 6)
  | [],s => pure s
  | z::zs,s => effect z l s >>= effects l zs

theorem runs (l : ℕ) (zs : List (List Bool)) (B : ℕ) :
    SRuns (batch l B zs).machine (batch l B zs).time (Ready B) (effects l zs) := by
  induction zs generalizing B with
  | nil =>
    let p := Prog.nop (0 : Fin 6)
    have hh := SRuns.lift (ops' := 1) (srunsProg (.prog p) (wf_of_lf _ trivial) (fun _ => B))
    have fit : ∀ s, Ready B s → Fits s (fun _ => B) := by
      intro s hs; obtain ⟨q,acc,st,rfl,hq,ha,hst⟩ := hs
      intro i; fin_cases i <;> simp_all [base,Inline.layout]
    apply GGMRoutine.sruns_congr (hh.mono le_rfl fit)
    intro s _ σ O u
    have hc : p.CoinFree := rfl
    simp [effects,ProbOracleComp.runWith_sample,ProbOracleComp.runWith_pure,XProg.denote,
        denote_eq_run_of_coinFree p hc,p]
  | cons z zs ih =>
    exact (step z l B).seq (ih (stepB B l)) (fun _ hs _ ht => next hs ht)

theorem realizes {σ : Type} (O : Fin 1 × List Bool → StateT σ PMF (List Bool))
    (l B : ℕ) (zs : List (List Bool)) (s : Store 6) (hs : Ready B s) :
    Relay.FwdRuns O (batch l B zs) s (fun t => ProbOracleComp.runWith O (effects l zs s) t) := by
  exact fwdRuns_of_sruns O _ _ (runs l zs B) s hs

def reply (h : List Bool → List Bool) (l : ℕ) (zs : List (List Bool)) : List Bool :=
  encodeTuple (zs.map fun z => (h z).take l)

theorem point_width (ι g : ℕ) : ∀ z ∈ points ι g, z.length = ι+3 := by
  intro z hz
  obtain ⟨j,_,hz⟩ := List.mem_flatMap.mp hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with h|h|h|h|h|h|h|h <;> subst z <;> apply length_pt

theorem pure_effects (h : List Bool → List Bool) (n l : ℕ) (zs : List (List Bool))
    (hw : ∀ z ∈ zs, z.length = n) (q acc st : List Bool) (u : Unit) :
    ProbOracleComp.runWith (PRF.evalOracle n (fun z => PMF.pure (h z)))
      (effects l zs (base q acc st)) u = PMF.pure (base q (acc ++ reply h l zs) st,u) := by
  induction zs generalizing acc with
  | nil => simp [effects,reply,encodeTuple,MultiTapeTM.encList_nil,ProbOracleComp.runWith_pure]
  | cons z zs ih =>
    have hz := hw z (by simp)
    have hzs := fun a (ha : a ∈ zs) => hw a (by simp [ha])
    simp only [effects,effect,ProbOracleComp.runWith_bind,ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_query,PRF.evalOracle,hz,ite_true,PMF.pure_map,PMF.pure_bind,
      Prod.map_apply,id_eq,append_base,ih hzs]
    simp [reply,encodeTuple,MultiTapeTM.encList_cons,List.append_assoc]

theorem realizes_points (h : List Bool → List Bool) (ι g κ B : ℕ) (q acc st : List Bool)
    (hq : q.length ≤ B) (ha : acc.length ≤ B) (hs : st.length ≤ B) :
    Relay.FwdRuns (PRF.evalOracle (ι+3) (fun z => PMF.pure (h z)))
      (batch (κ+1) B (points ι g)) (base q acc st)
      (fun u => PMF.pure (base q (acc ++ reply h (κ+1) (points ι g)) st,u)) := by
  have hh := realizes (PRF.evalOracle (ι+3) (fun z => PMF.pure (h z))) (κ+1) B (points ι g)
    (base q acc st) ⟨q,acc,st,rfl,hq,ha,hs⟩
  simpa only [pure_effects h (ι+3) (κ+1) (points ι g) (point_width ι g)] using hh

/-- A common step bound, with the longest query width and largest accumulated frame budget. -/
def timeStep (n l T : ℕ) :=
  let c := T + 2*n + 2*l + 2
  (2*n+1+l+1)*(2*(c+(2*n+1+l+1))+5) + queryTime n l + (5*l+3)*(2*(c+(5*l+3))+5)

def stateStep (n l : ℕ) := 60*(2*n+1+l+1) + 12 + 60*(5*l+3)

theorem batch_time (zs : List (List Bool)) (n l B T : ℕ)
    (hw : ∀ z ∈ zs, z.length = n) (hT : B + zs.length*(2*l+1) ≤ T) :
    (batch l B zs).time ≤ zs.length*timeStep n l T + (2*(T+1)+5) := by
  induction zs generalizing B with
  | nil =>
    change (nop (0 : Fin 6)).timeBoundT _ ≤ _
    have hh := timeBoundT_le_pcount (nop (0 : Fin 6)) trivial (fun _ => B) (fun _ => le_rfl)
    simp [nop,pcount] at hh ⊢
    simp at hT
    omega
  | cons z zs ih =>
    have hz := hw z (by simp)
    have hT' : stepB B l + zs.length*(2*l+1) ≤ T := by
      simpa [List.length_cons,Nat.succ_mul,stepB,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hT
    have ht := ih (stepB B l) (fun w hw' => hw w (by simp [hw'])) hT'
    have hb : B ≤ T := by omega
    have hc : clock z l B ≤ timeStep n l T := by
      apply (clock_le ..).trans
      simp only [timeStep,cap,hz]
      gcongr
    change clock z l B + (batch l (stepB B l) zs).time ≤ _
    simp only [List.length_cons,Nat.succ_mul]
    omega

theorem batch_states (zs : List (List Bool)) (n l B : ℕ) (hw : ∀ z ∈ zs, z.length = n) :
    Fintype.card (batch l B zs).State ≤ zs.length * stateStep n l + 60 := by
  induction zs generalizing B with
  | nil =>
    rw [← Nat.card_eq_fintype_card]
    change Nat.card (XProg.prog (Prog.nop (0 : Fin 6))).State ≤ _
    rw [Nat.card_eq_fintype_card,XProg.card_state]
    norm_num [XProg.size,Prog.nop,Prog.size,Prim.pad]
  | cons z zs ih =>
    have hz := hw z (by simp)
    have hc := states_le z l B
    rw [hz] at hc
    change Fintype.card (routine z l B).State ≤ stateStep n l at hc
    have ht := ih (stepB B l) (fun w hw' => hw w (by simp [hw']))
    rw [← Nat.card_eq_fintype_card]
    change Nat.card ((routine z l B).State ⊕ (batch l (stepB B l) zs).State) ≤ _
    rw [Nat.card_sum,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
    simp only [List.length_cons,Nat.succ_mul]
    omega

end Foundations.Yao.HostBatch
