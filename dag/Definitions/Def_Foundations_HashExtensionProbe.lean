import Definitions.Def_Foundations_EncodedPRFPrefixSecurity
import Definitions.Def_Foundations_QFetch
import Definitions.Def_Foundations_GlueP_Bounded

/-! # A two-query machine for equality of prefix-free PRF replies (Theorem 7.3)
The driver makes two requests. The first handler saves the full first reply on
private tape two. The second compares that tape with the second reply. Only the
one-bit equality result enters the driver's finite control. -/
namespace Foundations.HashExtensionProbe
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MRoutine ElGamalM
open EncodedPRFForward (W)
open RejectionForward (ports)

def pre (x : W) (n : ℕ) : Prog 6 := NumberKit.emitW 4 (MultiTapeTM.frame x ++ List.replicate n true)
def post (first : Bool) : Prog 6 :=
  (if first then .prim (.copy 2 3) else .prim (.eq 2 3 1)) ⨾ .prim (.clear 3) ⨾ .prim (.clear 4)
def cap (T : ℕ) (x : W) (n : ℕ) := T+2*x.length+n+2
noncomputable def clock (T : ℕ) (x : W) (n : ℕ) (first : Bool) :=
  (pre x n).timeBoundT (fun _ => cap T x n) + queryTime x.length n +
  (post first).timeBoundT (fun _ => cap T x n)
noncomputable def routine (T : ℕ) (x : W) (n : ℕ) (first : Bool) : Relay.FwdRoutine 6 1 :=
  seqQ (.prog (pre x n)) 0 ports (.prog (post first)) (clock T x n first)

def result (first : Bool) (s y : W) : W × W := if first then ([],y) else ([decide (s=y)],s)
theorem law {σ : Type} (O : Fin 1 × W → StateT σ PMF W) (T : ℕ) (x q s : W) (n : ℕ)
    (first : Bool) (hq : q.length ≤ T) (hs : s.length ≤ n) :
    Relay.FwdRuns O (routine T x n first) (Inline.layout (m := 3) q [] s)
      (fun u => (O (0,x) u).map fun r =>
        let z := result first s (r.1.take n)
        (Inline.layout q z.1 z.2,r.2)) := by
  let initial := Inline.layout (m := 3) q [] s
  let z := RejectionForward.staged q s x n
  have hp : (XProg.prog (pre x n)).law initial = PMF.pure z := by
    simp only [XProg.law,XProg.denote,pre,denote_eq_run_of_coinFree _ (NumberKit.coinFree_emitW ..),
      ProbComp.eval_pure,NumberKit.run_emitW]
    congr 1
  have hm (v : Store 6) (hv : v ∈ ((XProg.prog (pre x n)).law initial).support) : v=z := by
    simpa [hp] using hv
  have lf : (post first).LoopFree := by cases first <;> exact ⟨trivial,trivial,trivial⟩
  have h := fwdRuns_seq_query O (.prog (pre x n)) (wf_of_lf _ (DHM.lf_emitW ..))
    (fun _ => cap T x n) 0 ports n x.length (fun _ => x) (.prog (post first))
    (wf_of_lf _ lf) (fun _ => cap T x n) initial
    (by intro i; fin_cases i <;> simp [initial,Inline.layout,cap] <;> omega)
    (by intro v hv; rw [hm v hv]; exact ⟨rfl,le_rfl,rfl,rfl⟩)
    (by intro v hv w hw i; rw [hm v hv]; fin_cases i <;>
        simp [z,RejectionForward.staged,ports,tOut,Inline.layout,cap,MultiTapeTM.length_frame] <;> omega)
  convert h using 1 <;> try rfl
  funext u
  rw [hp,PMF.pure_bind,← PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro r _
  have cf : (post first).CoinFree := by cases first <;> rfl
  simp only [Function.comp_apply,XProg.law,XProg.denote,denote_eq_run_of_coinFree _ cf,
    ProbComp.eval_pure,PMF.pure_map]
  congr 2
  funext i
  cases first <;> fin_cases i <;> simp [post,result,run_seq,run_prim,Prim.apply,z,
    RejectionForward.staged,Inline.layout,ports,tOut]

noncomputable def echo : Machine := GlueP.boundedM (.prim (.copy 41 0)) 1
noncomputable def driverOf (C : Machine) : Machine 2 := QFetch.fetchM 1 [] 0 (QFetch.fetchM 0 [] 1 C)
noncomputable abbrev driver := driverOf echo
def arg (a b : W) (o : Fin 2) := if o=1 then a else b
noncomputable def handlersOf (T : ℕ) (a b : W) (n : ℕ) (o : Fin 2) :=
  routine T (arg a b o) n (decide (o=1))
noncomputable abbrev handlers := handlersOf driver.time
noncomputable def limitOf (T : ℕ) (a b : W) (n : ℕ) := max (clock T a n true) (clock T b n false)
noncomputable abbrev limit := limitOf driver.time
noncomputable def machine (a b : W) (n : ℕ) :=
  InlineFwd.fwdMachine (handlers a b n) driver [] (limit a b n) 1

noncomputable def joined {σ : Type} (O : Fin 1 × W → StateT σ PMF W) (a b : W) (n : ℕ)
    (q : Fin 2 × W) (s : W × σ) : PMF (W × (W × σ)) :=
  (O (0,arg a b q.1) s.2).map fun r =>
    let z := result (decide (q.1=1)) s.1 (r.1.take n)
    (z.1,z.2,r.2)

theorem driver_law_core (C : Machine) (out : ∀ w : W, w.length ≤ 1 → C.run w = PMF.pure w) {σ : Type} (O : Fin 1 × W → StateT σ PMF W) (a b : W) (n : ℕ)
    (x : W) (t : σ) :
    (InlineFwd.fwdMachine (handlersOf (driverOf C).time a b n) (driverOf C) [] (limitOf (driverOf C).time a b n) 1).runWith O x t = (O (0,a) t).bind fun r =>
      (O (0,b) r.2).map fun v => ([decide (r.1.take n = v.1.take n)],v.2) := by
  let T := (driverOf C).time
  have clocks (o : Fin 2) : (handlersOf T a b n o).time ≤ limitOf T a b n := by
    fin_cases o
    · exact Nat.le_max_right ..
    · exact Nat.le_max_left ..
  rw [InlineFwd.runWith_fwdMachine (handlersOf T a b n) (driverOf C) [] _ _ O id
      (fun s : W => s.length ≤ n) (joined O a b n)
      clocks
      (by intro o q s hq hs
          simpa [handlersOf,joined,PMF.map_comp,Function.comp_def] using
            law O T (arg a b o) q s n (decide (o=1)) hq hs)
      (by intro o q s t _ hs r hr
          obtain ⟨v,hv,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
          fin_cases o <;> simp [result,hs,List.length_take_le])
      [] (by simp) rfl]
  rw [driverOf,QFetch.runWith_fetchM]
  simp only [joined,arg,Fin.last,↓reduceIte,decide_true,result,PMF.bind_map,
    Function.comp_apply,PMF.map_bind,QFetch.runWith_fetchM]
  apply congrArg (PMF.bind (O (0,a) t))
  funext r
  simp only [Fin.castSucc,Fin.mk_zero,show ¬ (0 : Fin 2) = 1 by decide,decide_false,
    Bool.false_eq_true,↓reduceIte,PMF.bind_map,Function.comp_apply,PMF.map_bind,← PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro v _
  let w := [decide (r.1.take n = v.1.take n)]
  have rd : (QFetch.readN (N := 1) w (1+1)).1 = w := by
    rw [QFetch.readN_eq 1 w (by simp [w]) _ le_rfl,List.take_of_length_le (by simp [w])]
  change ((C.runWith _ (QFetch.readN (N := 1) w (1+1)).1 (_,v.2)).map _) = PMF.pure (w,v.2)
  rw [rd]
  rw [LamportR.runWith_closed,out w (by simp [w]),PMF.pure_map,PMF.pure_map]

theorem driver_law {σ : Type} (O : Fin 1 × W → StateT σ PMF W) (a b : W) (n : ℕ)
    (x : W) (t : σ) :
    (machine a b n).runWith O x t = (O (0,a) t).bind fun r =>
      (O (0,b) r.2).map fun v => ([decide (r.1.take n = v.1.take n)],v.2) := by
  apply driver_law_core echo _ O
  intro w hw
  rw [echo,GlueP.run_boundedM _ (by trivial) (by rfl),List.take_of_length_le (by omega),run_prim]
  simp [Prim.apply,inputStore]

end Foundations.HashExtensionProbe
