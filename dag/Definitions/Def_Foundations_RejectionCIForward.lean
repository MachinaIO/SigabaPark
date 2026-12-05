import Definitions.Def_Foundations_RejectionCIPhase
import Definitions.Def_Foundations_RejectionCPA

/-! Boneh–Shoup Theorem 9.1. The phase relay forwards the two original
channels until the decryption countdown reaches zero. A frozen branch sends
an empty request on the same internal channel and discards its response.
The inner rejection router leaves its state unchanged on these requests. -/
namespace Foundations.RejectionCIForward
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MRoutine ElGamalM
open RejectionCIPhase
open RejectionForward (ports cap staged)

def updated (dec : Bool) (q : List Bool) (s : Phase) := if dec then advance q s else s

def pending : Phase → Bool
  | .inl _ => true
  | .inr _ => false

def pre (dec : Bool) (Q L : ℕ) : Prog 6 :=
  (if dec then tick else Prog.nop 1) ⨾
  .ifBit 2 (RejectionCPA.denied L) (RejectionForward.prepare Q L)

def post : Prog 6 :=
  .ifBit 2 (Prog.nop 1) (.prim (.copy 1 3)) ⨾ .prim (.clear 3) ⨾ .prim (.clear 4)

theorem pre_lf (d : Bool) (Q L : ℕ) : (pre d Q L).LoopFree := by
  cases d <;> simp [pre,tick,Prog.nop,LoopFree,RejectionCPA.denied,DHM.lf_emitW,RejectionForward.prep_lf]
theorem pre_cf (d : Bool) (Q L : ℕ) : (pre d Q L).CoinFree := by
  have h := RejectionForward.prep_cf Q L
  have e := NumberKit.coinFree_emitW (4 : Fin 6) (false :: List.replicate L true)
  cases d <;> simp_all [pre,tick,Prog.nop,RejectionCPA.denied,CoinFree,coinFreeB]
theorem post_lf : post.LoopFree := by simp [post,Prog.nop,LoopFree]
theorem post_cf : post.CoinFree := by rfl

theorem pre_run (d : Bool) (Q L : ℕ) (q : List Bool) (s : Phase) (hq : q.length ≤ Q) :
    (pre d Q L).run (Inline.layout (m := 3) q [] (word s)) =
      staged q (word (updated d q s)) (if pending (updated d q s) then q else []) L := by
  have h : (if d then tick else Prog.nop 1).run (Inline.layout (m := 3) q [] (word s)) =
      Inline.layout q [] (word (updated d q s)) := by
    cases d <;> first | exact tick_run .. | simp [updated,run_nop]
  rw [pre,run_seq,h,run_ifBit]
  cases updated d q s with
  | inl j => simpa [pending,word,Inline.layout,hd] using
        RejectionForward.run_prepare Q L q (word (.inl j)) hq
  | inr c =>
    simp only [word,Inline.layout,hd,List.headD_cons,ite_true,RejectionCPA.denied,NumberKit.run_emitW,pending,
      Bool.false_eq_true,ite_false]
    funext i; fin_cases i <;> simp [staged,Inline.layout,MultiTapeTM.frame]

theorem post_run (q c : List Bool) (s : Phase) (L : ℕ) :
    post.run (Function.update (staged q (word s) (if pending s then q else []) L) 3 c) =
      Inline.layout (m := 3) q (if pending s then c else []) (word s) := by
  cases s <;> funext i <;> fin_cases i <;>
    simp [post,pending,word,staged,Inline.layout,Prog.nop,Prim.apply,hd,run_seq,run_prim,run_ifBit]

def budget (Q L B : ℕ) := cap Q L B + Q + 2

noncomputable def clock (d : Bool) (Q L B : ℕ) :=
  (pre d Q L).timeBoundT (fun _ => budget Q L B) + queryTime Q L +
    post.timeBoundT (fun _ => budget Q L B)

noncomputable def routine {ops : ℕ} (op : Fin ops) (d : Bool) (Q L B : ℕ) :
    Relay.FwdRoutine 6 ops :=
  seqQ (.prog (pre d Q L)) op ports (.prog post) (clock d Q L B)

theorem realizes {ops : ℕ} {σ : Type} (O : Fin ops × List Bool → StateT σ PMF (List Bool))
    (op : Fin ops) (d : Bool) (Q L B : ℕ) (q : List Bool) (s : Phase)
    (hq : q.length ≤ Q) (hs : (word s).length ≤ B)
    (hc : ∀ req u r, r ∈ (O (op,req) u).support → r.1.length ≤ L) :
    let s' := updated d q s
    let req := if pending s' then q else []
    Relay.FwdRuns O (routine op d Q L B) (Inline.layout (m := 3) q [] (word s))
      (fun u => (O (op,req) u).map fun r =>
        (Inline.layout q (if pending s' then r.1 else []) (word s'),r.2)) := by
  dsimp only
  let s' := updated d q s
  let req := if pending s' then q else []
  let v := Inline.layout (m := 3) q [] (word s)
  let z := staged q (word s') req L
  have hp : (XProg.prog (pre d Q L)).law v = PMF.pure z := by
    simp [v,z,s',req,XProg.law,XProg.denote,denote_eq_run_of_coinFree _ (pre_cf ..),pre_run _ _ _ _ _ hq]
  have fits : Fits v (fun _ => budget Q L B) := by
    intro i; fin_cases i <;> simp [v,Inline.layout,budget,cap] <;> omega
  have hz : (word s').length ≤ B+Q+1 := by
    rcases s with j | c
    · cases d <;> cases j <;> simp_all [s',updated,advance,word] <;> omega
    · cases d <;> simp_all [s',updated,advance,word] <;> omega
  have hreq : req.length ≤ Q := by cases h : pending s' <;> simp [req,h,hq]
  have mid (v' : Store 6) (hv : v' ∈ ((XProg.prog (pre d Q L)).law v).support) : v' = z := by
    simpa [hp] using hv
  have h := fwdRuns_seq_query O (.prog (pre d Q L)) (wf_of_lf _ (pre_lf ..)) (fun _ => budget Q L B)
    op ports L Q (fun _ => req) (.prog post) (wf_of_lf _ post_lf) (fun _ => budget Q L B) v fits
    (by intro v' hv; rw [mid v' hv]; exact ⟨rfl,hreq,rfl,rfl⟩)
    (by intro v' hv w hw i; rw [mid v' hv]; fin_cases i <;>
        simp [z,staged,ports,tOut,Inline.layout,budget,cap,MultiTapeTM.length_frame] <;> omega)
  convert h using 1 <;> try rfl
  funext u
  rw [hp,PMF.pure_bind,← PMF.bind_pure_comp]
  apply Cslib.Probability.PMF.bind_congr_on_support
  intro r hr
  simp only [Function.comp_apply,XProg.law,XProg.denote,denote_eq_run_of_coinFree _ post_cf,
    ProbComp.eval_pure,PMF.pure_map]
  change PMF.pure _ = PMF.pure (post.run (Function.update z 3 (r.1.take L)),r.2)
  rw [List.take_of_length_le (hc req u r hr)]
  simp [z,req,post_run,s']

end Foundations.RejectionCIForward
