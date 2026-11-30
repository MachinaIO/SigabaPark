import Definitions.Def_Foundations_Yao_ReductionMachine
import Definitions.Def_Foundations_MachineRoutine_Seq
import Definitions.Def_Foundations_ElGamal_Machines
import Definitions.Def_Foundations_DH_Machines

/-! One host-query phase for the hybrid handler. The response can be any word.
The phase appends just its framed prefix and clears the query registers. -/

namespace Foundations.Yao.HostPoint

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MRoutine ElGamalM

def ports : Fin 3 ↪ Fin 6 := ⟨Fin.natAdd 3, Fin.natAdd_injective _ _⟩

def request (z : List Bool) (l : ℕ) := MultiTapeTM.frame z ++ List.replicate l true

def pre (z : List Bool) (l : ℕ) : Prog 6 := NumberKit.emitW 4 (request z l)

def post (l : ℕ) : Prog 6 := frmN 1 3 l ⨾ .prim (.clear 4)

def cap (z : List Bool) (l B : ℕ) := B + 2*z.length + 2*l + 2

noncomputable def clock (z : List Bool) (l B : ℕ) :=
  (pre z l).timeBoundT (fun _ => cap z l B) + queryTime z.length l +
    (post l).timeBoundT (fun _ => cap z l B)

noncomputable def routine (z : List Bool) (l B : ℕ) : Relay.FwdRoutine 6 1 :=
  seqQ (.prog (pre z l)) 0 ports (.prog (post l)) (clock z l B)

def base (q acc state : List Bool) := Inline.layout (m := 3) q acc state

def mid (q acc state z : List Bool) (l : ℕ) :=
  Function.update (base q acc state) (4 : Fin 6) (request z l)

theorem run_pre (q acc state z : List Bool) (l : ℕ) :
    (pre z l).run (base q acc state) = mid q acc state z l := by
  rw [pre,NumberKit.run_emitW]
  rfl

theorem run_post (q acc state z w : List Bool) (l : ℕ) (hw : w.length ≤ l) :
    (post l).run (Function.update (mid q acc state z l) 3 w) =
    base q (acc ++ MultiTapeTM.frame w) state := by
  rw [post,run_seq,run_frmN (by decide) _ _ (by simpa using hw),run_prim]
  funext i
  fin_cases i <;> simp [mid,base,Inline.layout,Prim.apply]

theorem realizes {σ : Type} (O : Fin 1 × List Bool → StateT σ PMF (List Bool))
    (q acc state z : List Bool) (l B : ℕ) (hq : q.length ≤ B) (ha : acc.length ≤ B)
    (hs : state.length ≤ B) :
    Relay.FwdRuns O (routine z l B) (base q acc state) fun t =>
      (O (0,z) t).map fun r => (base q (acc ++ MultiTapeTM.frame (r.1.take l)) state,r.2) := by
  let s := base q acc state
  let v := mid q acc state z l
  have lp : (pre z l).LoopFree := DHM.lf_emitW .. 
  have lc : (pre z l).CoinFree := NumberKit.coinFree_emitW ..
  have lq : (post l).LoopFree := ⟨lf_frmN ..,trivial⟩
  have ld : (post l).CoinFree := by
    simpa [post,Prog.CoinFree,coinFreeB] using cf_frmN (1 : Fin 6) 3 l
  have prep : (XProg.prog (pre z l)).law s = PMF.pure v := by
    simp [XProg.law,XProg.denote,denote_eq_run_of_coinFree _ lc,s,v,run_pre]
  have fit : Fits s (fun _ => cap z l B) := by
    intro i; fin_cases i <;> simp [s,base,Inline.layout,cap] <;> omega
  have eqv (a : Store 6) (h : a ∈ ((XProg.prog (pre z l)).law s).support) : a = v := by
    simpa [prep] using h
  have spec := fwdRuns_seq_query O (.prog (pre z l)) (wf_of_lf _ lp) (fun _ => cap z l B)
    0 ports l z.length (fun _ => z) (.prog (post l)) (wf_of_lf _ lq) (fun _ => cap z l B)
    s fit (by intro a h; rw [eqv a h]; exact ⟨rfl,le_rfl,rfl,rfl⟩)
    (by intro a h w hw i; rw [eqv a h]; fin_cases i <;>
        simp [v,mid,base,ports,tOut,Inline.layout,cap,request,MultiTapeTM.length_frame] <;> omega)
  change Relay.FwdRuns O _ s _
  unfold routine clock
  convert spec using 1 <;> try rfl
  funext t
  rw [prep, PMF.pure_bind, ← PMF.bind_pure_comp]
  apply Cslib.Probability.PMF.bind_congr_on_support
  intro r _
  simp only [Function.comp_apply,XProg.law,XProg.denote,denote_eq_run_of_coinFree _ ld,
    ProbComp.eval_pure,PMF.pure_map]
  change PMF.pure _ = PMF.pure ((post l).run (Function.update v 3 (r.1.take l)),r.2)
  rw [run_post _ _ _ _ _ _ (List.length_take_le ..)]

theorem realizes_point (h : List Bool → List Bool) (q acc state : List Bool) (ι j κ B : ℕ)
    (a b side : Bool) (hq : q.length ≤ B) (ha : acc.length ≤ B) (hs : state.length ≤ B) :
    let z := pt ι j a b side
    Relay.FwdRuns (PRF.evalOracle (ι+3) (fun t => PMF.pure (h t))) (routine z (κ+1) B)
      (base q acc state) fun t => PMF.pure (base q (acc ++ MultiTapeTM.frame ((h z).take (κ+1))) state,t) := by
  simpa [PRF.evalOracle,length_pt] using realizes (PRF.evalOracle (ι+3) (fun t => PMF.pure (h t)))
    q acc state (pt ι j a b side) (κ+1) B hq ha hs

theorem clock_le (z : List Bool) (l B : ℕ) :
    clock z l B ≤
      (2*z.length+1+l+1)*(2*(cap z l B+(2*z.length+1+l+1))+5) +
      queryTime z.length l + (5*l+3)*(2*(cap z l B+(5*l+3))+5) := by
  have hpre : pcount (pre z l) = 2*z.length+1+l+1 := by
    simp [pre,DHM.pcount_emitW,request,MultiTapeTM.length_frame]
  have hpost : pcount (post l) = 5*l+3 := by simp [post,pcount,pcount_frmN]
  have h₁ := timeBoundT_le_pcount (pre z l) (DHM.lf_emitW ..) (fun _ => cap z l B) (fun _ => le_rfl)
  have h₂ := timeBoundT_le_pcount (post l) ⟨lf_frmN ..,trivial⟩ (fun _ => cap z l B) (fun _ => le_rfl)
  rw [hpre] at h₁
  rw [hpost] at h₂
  exact Nat.add_le_add (Nat.add_le_add_right h₁ _) h₂

theorem states_le (z : List Bool) (l B : ℕ) :
    Fintype.card (routine z l B).State ≤ 60*(2*z.length+1+l+1) + 12 + 60*(5*l+3) := by
  rw [routine,states_seqQ]
  change (pre z l).size + 12 + (post l).size ≤ _
  have hp := DHM.size_le_of_loopFree (p := pre z l) (DHM.lf_emitW ..)
  have hq := DHM.size_le_of_loopFree (p := post l) ⟨lf_frmN ..,trivial⟩
  simp only [pre,DHM.pcount_emitW,request,List.length_append,MultiTapeTM.length_frame,
    List.length_replicate] at hp
  simp only [post,pcount,pcount_frmN] at hq
  unfold pre post request
  omega

end Foundations.Yao.HostPoint
