import Definitions.Def_Foundations_RejectionAdmission
import Definitions.Def_Foundations_InlineForward
import Definitions.Def_Foundations_ElGamal_Reduction

/-! The CPA wrapper for Boneh–Shoup Theorem 9.1. A rejected encryption request
is relayed as the empty (malformed) CPA request, whose answer is empty and
whose host state is unchanged. Thus each encryption request of the simulated
machine costs one host call, and decryption costs none. -/
namespace Foundations.RejectionCPA
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MRoutine ElGamalM
open RejectionAdmission (check checked allow slots)
open RejectionForward (save cap ports)

def approved (Q L : ℕ) : Prog 6 :=
  .prim (.cons 1 true) ⨾ .prim (.clear 4) ⨾ RejectionForward.prepare Q L

def denied (L : ℕ) : Prog 6 := NumberKit.emitW 4 (false :: List.replicate L true)

noncomputable def pre (p : Cipher.Params) (one : Bool) (Q L : ℕ) : Prog 6 :=
  check one Q (L+1) p ⨾ .ifBit 4 (approved Q L) (denied L)

def post (L B : ℕ) : Prog 6 :=
  .ifBlank 1 (.prim (.clear 3) ⨾ .prim (.clear 4)) (save L B)

def ready (q log : List Bool) (yes : Bool) (L : ℕ) : Store 6 :=
  Function.update (Inline.layout (m := 3) q (if yes then [true] else []) log) 4
    (MultiTapeTM.frame (if yes then q else []) ++ List.replicate L true)

theorem pre_lf (p : Cipher.Params) (one : Bool) (Q L : ℕ) : (pre p one Q L).LoopFree :=
  ⟨RejectionAdmission.check_lf ..,⟨trivial,trivial,RejectionForward.prep_lf ..⟩,DHM.lf_emitW ..⟩

theorem pre_cf (p : Cipher.Params) (one : Bool) (Q L : ℕ) : (pre p one Q L).CoinFree := by
  simpa [pre,approved,denied,CoinFree,coinFreeB] using
    And.intro (RejectionAdmission.check_cf one Q (L+1) p) (And.intro
      (RejectionForward.prep_cf Q L) (NumberKit.coinFree_emitW (4:Fin 6) (false :: List.replicate L true)))

theorem post_lf (L B : ℕ) : (post L B).LoopFree := ⟨⟨trivial,trivial⟩,RejectionForward.save_lf ..⟩

theorem post_cf (L B : ℕ) : (post L B).CoinFree := by
  simpa [post,CoinFree,coinFreeB] using RejectionForward.save_cf L B

theorem run_pre (p : Cipher.Params) (one : Bool) (Q L : ℕ) (cs : List (List Bool)) (q : List Bool)
    (hq : q.length ≤ Q) (he : ∀ c ∈ cs, c.length ≤ L) :
    (pre p one Q L).run (Inline.layout (m := 3) q [] (encodeTuple cs)) =
      ready q (encodeTuple cs) (allow one Q p cs q) L := by
  rw [pre,run_seq,RejectionAdmission.check_run one Q (L+1) p cs q (fun c hc => Nat.lt_succ_of_le (he c hc)),run_ifBit]
  cases h : allow one Q p cs q with
  | false =>
    simp only [checked,Function.update_self,Bool.false_eq_true,ite_false,hd,List.headD_nil,
      Bool.false_eq_true,ite_false]
    rw [denied,NumberKit.run_emitW]
    funext i; fin_cases i <;> simp [ready,Inline.layout,MultiTapeTM.frame]
  | true =>
    simp only [checked,Function.update_self,ite_true,hd,List.headD_cons]
    simp only [approved,RejectionForward.prepare,run_seq,run_prim]
    rw [run_frmN (by decide) _ _ (by simpa [Prim.apply,Inline.layout] using hq),NumberKit.run_emitW]
    funext i; fin_cases i <;> simp [ready,Prim.apply,Inline.layout]

theorem run_post (L B : ℕ) (q log c : List Bool) (yes : Bool)
    (hc : c.length ≤ L) (hl : log.length ≤ B) :
    (post L B).run (Function.update (ready q log yes L) 3 c) =
      Inline.layout (m := 3) q (if yes then c else []) (if yes then MultiTapeTM.frame c ++ log else log) := by
  rw [post,run_ifBlank]
  cases yes with
  | false =>
    simp only [ready,Function.update_of_ne (by decide : (1:Fin 6) ≠ 3),
      Function.update_of_ne (by decide : (1:Fin 6) ≠ 4),Inline.layout]
    funext i; fin_cases i <;> simp [run_seq,run_prim,Prim.apply,Inline.layout]
  | true =>
    rw [if_neg (by simp [ready,Inline.layout])]
    simp only [ite_true]
    simp only [RejectionForward.save,run_seq,run_prim]
    rw [run_frmN (by decide) _ _ (by simpa [Prim.apply] using hc),run_appendP (by decide)]
    funext i; fin_cases i <;> simp [ready,Inline.layout,Prim.apply,List.take_of_length_le hl,List.drop_eq_nil_of_le hl]

noncomputable def encClock (p : Cipher.Params) (one : Bool) (Q L B : ℕ) :=
  (pre p one Q L).timeBoundT (fun _ => cap Q L B) + queryTime Q L +
    (post L B).timeBoundT (fun _ => cap Q L B)

noncomputable def encHandler (p : Cipher.Params) (one : Bool) (Q L B : ℕ) : Relay.FwdRoutine 6 1 :=
  seqQ (.prog (pre p one Q L)) 0 ports (.prog (post L B)) (encClock p one Q L B)

theorem enc_law {σ : Type} (O : Fin 1 × List Bool → StateT σ PMF (List Bool))
    (p : Cipher.Params) (one : Bool) (Q L B : ℕ) (q : List Bool) (cs : List (List Bool))
    (hq : q.length ≤ Q) (he : ∀ c ∈ cs, c.length ≤ L) (hl : (encodeTuple cs).length ≤ B)
    (hc : ∀ w u, ∀ r ∈ (O (0,w) u).support, r.1.length ≤ L)
    (hd : ∀ u, O (0,[]) u = PMF.pure ([],u)) :
    Relay.FwdRuns O (encHandler p one Q L B) (Inline.layout (m := 3) q [] (encodeTuple cs))
      (fun u => if allow one Q p cs q then (O (0,q) u).map fun r =>
        (Inline.layout q r.1 (encodeTuple (r.1 :: cs)),r.2)
        else PMF.pure (Inline.layout q [] (encodeTuple cs),u)) := by
  let yes := allow one Q p cs q
  let request := if yes then q else []
  let s := Inline.layout (m := 3) q [] (encodeTuple cs)
  let z := ready q (encodeTuple cs) yes L
  have hp : (XProg.prog (pre p one Q L)).law s = PMF.pure z := by
    simp [s,z,yes,XProg.law,XProg.denote,denote_eq_run_of_coinFree _ (pre_cf ..),run_pre _ _ _ _ _ _ hq he]
  have fits : Fits s (fun _ => cap Q L B) := by intro i; fin_cases i <;> simp [s,Inline.layout,cap] <;> omega
  have mid (v : Store 6) (hv : v ∈ ((XProg.prog (pre p one Q L)).law s).support) : v = z := by simpa [hp] using hv
  have hrq : request.length ≤ Q := by cases e : yes <;> simp [request,e,hq]
  have hh := fwdRuns_seq_query O (.prog (pre p one Q L)) (wf_of_lf _ (pre_lf ..))
    (fun _ => cap Q L B) 0 ports L Q (fun _ => request) (.prog (post L B))
    (wf_of_lf _ (post_lf ..)) (fun _ => cap Q L B) s fits
    (by intro v hv; rw [mid v hv]; exact ⟨rfl,hrq,rfl,rfl⟩)
    (by intro v hv w hw i; rw [mid v hv]; cases e : yes <;> fin_cases i <;>
        simp [z,ready,ports,tOut,Inline.layout,cap,MultiTapeTM.length_frame,e] <;> omega)
  unfold encHandler encClock
  convert hh using 1 <;> try rfl
  funext u
  rw [hp, PMF.pure_bind]
  change (if yes then _ else _) = _
  cases e : yes with
  | false =>
    simp [request,e,hd,XProg.law,XProg.denote,denote_eq_run_of_coinFree _ (post_cf ..),z,ports,tOut,
      run_post L B q (encodeTuple cs) [] false (by simp) hl]
  | true =>
    rw [if_pos rfl, ← PMF.bind_pure_comp]
    simp only [request,e,ite_true]
    apply Cslib.Probability.PMF.bind_congr_on_support
    intro r hr
    simp only [Function.comp_apply,XProg.law,XProg.denote,denote_eq_run_of_coinFree _ (post_cf ..),
      ProbComp.eval_pure,PMF.pure_map]
    have h := run_post L B q (encodeTuple cs) (r.1.take L) true (List.length_take_le ..) hl
    change PMF.pure _ = PMF.pure ((post L B).run (Function.update z 3 (r.1.take L)),r.2)
    rw [show z = ready q (encodeTuple cs) true L by simp [z,e],h,List.take_of_length_le (hc q u r hr)]
    rfl

end Foundations.RejectionCPA
