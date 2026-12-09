import Definitions.Def_Foundations_SigChallengeIDLaws
import Definitions.Def_Foundations_HashAuthTape

/-! # Domain checks for active challenge–response calls

A bounded loader rejects an oversized frame before the original authentication
machine can see it. The signing branch additionally tests the challenge length,
since the active prover channel accepts attacker-chosen words. A one-bit status
travels around the primitive call; on rejection the primitive's answer is erased.
-/
namespace Foundations.SigChallengeIDGuard
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MultiTapeTM
open GlueP GGMHM SigChallengeID ElGamalM HashAuthTape
abbrev W := List Bool

def dummy := encodeTuple [[],[]]
def success (v : Bool) (pw : W) (B : ℕ) : Prog 42 :=
  putW 5 pw ⨾ frmL 6 B (fields v) ⨾ putW 7 [true] ⨾ frmL 41 (8*B+8) [6,7]
def check (n : ℕ) : Prog 42 :=
  .prim (.copy 8 4) ⨾ .prim (.snoc 8 false) ⨾ dropL 8 n ⨾ putW 9 [false] ⨾ .prim (.eq 8 9 10)
def body (v : Bool) (pw : W) (n B : ℕ) : Prog 42 :=
  if v then success v pw B else check n ⨾ .ifBit 10 (success v pw B) (putW 41 dummy)
def preP (v : Bool) (pw : W) (n B : ℕ) := parseP [1,2,3,4] (body v pw n B) (B+1)

theorem success_flags (v : Bool) (pw : W) (B : ℕ) :
    (success v pw B).LoopFree ∧ (success v pw B).CoinFree := by
  exact ⟨⟨loopFree_putW ..,lf_frmL ..,loopFree_putW ..,lf_frmL ..⟩,
    SchnorrM.SchnorrImpl.cf_seq (coinFree_putW ..) (SchnorrM.SchnorrImpl.cf_seq (cf_frmL ..)
      (SchnorrM.SchnorrImpl.cf_seq (coinFree_putW ..) (cf_frmL ..)))⟩
theorem check_flags (n : ℕ) : (check n).LoopFree ∧ (check n).CoinFree := by
  refine ⟨⟨trivial,trivial,lf_dropL ..,loopFree_putW ..,trivial⟩,?_⟩
  exact SchnorrM.SchnorrImpl.cf_seq rfl (SchnorrM.SchnorrImpl.cf_seq rfl
    (SchnorrM.SchnorrImpl.cf_seq (cf_dropL ..) (SchnorrM.SchnorrImpl.cf_seq (coinFree_putW ..) rfl)))
theorem flags (v : Bool) (pw : W) (n B : ℕ) :
    (preP v pw n B).LoopFree ∧ (preP v pw n B).CoinFree := by
  refine ⟨lf_parseP _ ?_ _,?_⟩
  · cases v
    · exact ⟨(check_flags _).1,(success_flags ..).1,loopFree_putW ..⟩
    · exact (success_flags ..).1
  · apply SchnorrM.SchnorrImpl.cf_seq (cf_rdL ..)
    cases v
    · apply SchnorrM.SchnorrImpl.cf_seq (check_flags _).2
      exact Bool.and_eq_true_iff.mpr ⟨(success_flags ..).2,coinFree_putW ..⟩
    · exact (success_flags ..).2

def args (v : Bool) (pw k c z : W) := if v then [pw,k,c,z] else [pw,k,z]
def allowed (v : Bool) (n B : ℕ) (a k c z : W) : Bool :=
  decide ((encodeTuple [a,k,c,z]).length≤B ∧ (v=true ∨ z.length=n))

theorem packed (v : Bool) (pw k c z : W) (B : ℕ) (s : Store 42)
    (s2 : s 2=k) (s3 : s 3=c) (s4 : s 4=z) (s6 : s 6=[]) (s41 : s 41=[])
    (hp : pw.length≤B) (hk : k.length≤B) (hc : c.length≤B) (hz : z.length≤B) :
    (success v pw B).run s 41 = encodeTuple [encodeTuple (args v pw k c z),[true]] := by
  cases v <;> simp only [success,run_seq,run_putW,fields,ite_true,ite_false,Bool.false_eq_true]
  all_goals
    rw [run_frmL_full 6 _ _ _ (by decide) (by decide) (by
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      first
      | rcases hi with rfl|rfl|rfl|rfl <;> simp [s2,s3,s4,hp,hk,hc,hz]
      | rcases hi with rfl|rfl|rfl <;> simp [s2,s3,s4,hp,hk,hc,hz])]
    rw [run_frmL 41 _ _ _ (by decide) (by decide) (by
      intro i hi; simp at hi; rcases hi with rfl|rfl <;>
        simp [s2,s3,s4,s6,s41,encodeTuple_cons,encodeTuple_nil,clrL] <;> omega)]
    simp [args,s2,s3,s4,s6,s41,clrL]

theorem body_out (v : Bool) (pw k c z : W) (n B : ℕ) (s : Store 42)
    (s2 : s 2=k) (s3 : s 3=c) (s4 : s 4=z) (s6 : s 6=[]) (s41 : s 41=[])
    (hp : pw.length≤B) (hk : k.length≤B) (hc : c.length≤B) (hz : z.length≤B) :
    (body v pw n B).run s 41 = if v=true ∨ z.length=n then
      encodeTuple [encodeTuple (args v pw k c z),[true]] else dummy := by
  have eq : (z++[false]).drop n = [false] ↔ z.length=n := by
    constructor
    · intro p
      have l := congrArg List.length p
      simp at l; omega
    · rintro rfl; simp
  cases v
  · simp only [body,Bool.false_eq_true,ite_false,false_or,check,run_seq,run_prim,Prim.apply,
      run_dropL,run_putW,run_ifBit]
    by_cases h : z.length=n
    · simp [Function.update_apply,hd,s4,eq,h]
      apply packed <;> simp [Function.update_apply,s2,s3,s4,s6,s41,hp,hk,hc,hz]
    · simp [Function.update_apply,hd,s4,eq,h,run_putW]
  · exact (packed true pw k c z B s s2 s3 s4 s6 s41 hp hk hc hz).trans (by simp)

theorem pre_out (v : Bool) (pw a k c z : W) (n B : ℕ)
    (hp : pw.length≤B) (h : (encodeTuple [a,k,c,z]).length≤B) :
    (preP v pw n B).run (inputStore 0 (encodeTuple [a,k,c,z])) 41 =
      if v=true ∨ z.length=n then encodeTuple [encodeTuple (args v pw k c z),[true]] else dummy := by
  have hlen : 2*(a.length+k.length+c.length+z.length)+4 ≤ B := by
    simp [encodeTuple_cons,encodeTuple_nil] at h; omega
  simp only [preP,parseP,run_seq]
  rw [run_rdL_input [1,2,3,4] (by unfold Reserved;decide) (B+1) [a,k,c,z] rfl
    (by intro t ht; simp at ht; rcases ht with rfl|rfl|rfl|rfl <;> omega) _
    (by simp [inputStore]) (by simp [inputStore])
    (by intro i hi; simp at hi; rcases hi with rfl|rfl|rfl|rfl <;> simp [inputStore])
    (by intro i hi h0; simp [inputStore,h0])]
  apply body_out <;> first | assumption | rfl | omega

noncomputable def pre (v : Bool) (pw : W) (n B : ℕ) := guarded (preP v pw n B) B dummy

theorem pre_run (v : Bool) (pw a k c z : W) (n B : ℕ) (hp : pw.length≤B) :
    (pre v pw n B).run (encodeTuple [a,k,c,z]) =
      PMF.pure (if allowed v n B a k c z then encodeTuple [encodeTuple (args v pw k c z),[true]] else dummy) := by
  rw [pre,guarded_run _ (flags ..).1 (flags ..).2]
  by_cases h : (encodeTuple [a,k,c,z]).length≤B
  · simp [h,pre_out _ _ _ _ _ _ _ _ hp h,allowed]
  · simp [h,allowed]

end Foundations.SigChallengeIDGuard

namespace Foundations.SigChallengeIDGuard
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MultiTapeTM
open GlueP GGMHM SigChallengeID ElGamalM HashAuthTape

def finishP : Prog 42 := .ifBit 2 (.prim (.copy 41 1)) (.prim (.clear 41))
noncomputable def finish (T : ℕ) := parseM [1,2] finishP (T+2) (2*T+4)
theorem finish_run (T : ℕ) (u tag : W) (hu : u.length≤T) (ht : tag.length≤1) :
    (finish T).run (encodeTuple [u,tag]) = PMF.pure (if hd tag then u else []) := by
  rw [finish,run_parseM _ (by unfold Reserved;decide) _ (show finishP.LoopFree from ⟨trivial,trivial⟩)
    (show finishP.CoinFree from rfl) _ _ _ rfl
    (by intro w hw; simp at hw; rcases hw with rfl|rfl <;> omega)
    (by simp [encodeTuple_cons,encodeTuple_nil];omega)]
  cases h : hd tag <;> simp [finishP,run_ifBit,run_prim,Prim.apply,ld,updApp,h]

def carryLimit (B : ℕ) := 16*B+16
noncomputable def guardedCall (v : Bool) (pw : W) (n B : ℕ) (M : Machine) :=
  (pre v pw n B).andThenLin ((Carry.onFirst M (carryLimit B)).andThenLin (finish M.time))

theorem run_inner (M : Machine) (B : ℕ) (arg flag : W) (hf : flag.length≤1)
    (hl : (encodeTuple [arg,flag]).length ≤ carryLimit B) :
    ((Carry.onFirst M (carryLimit B)).andThenLin (finish M.time)).run (encodeTuple [arg,flag]) =
      if hd flag then M.run arg else PMF.pure [] := by
  rw [Machine.run_andThenLin,encodeTuple_cons,Carry.run_onFirst _ _ _ _ (by simpa [encodeTuple_cons] using hl),
    PMF.bind_map]
  trans (M.run arg).map (fun u => if hd flag then u else [])
  · rw [← PMF.bind_pure_comp]
    apply Probability.PMF.bind_congr_on_support
    intro u hu
    exact finish_run _ u flag (length_le_time_of_mem _ _ _ hu) hf
  · cases h : hd flag <;> simp only [Bool.false_eq_true,ite_false,ite_true]
    · exact PMF.map_const _ _
    · exact PMF.map_id _

theorem guardedCall_run (v : Bool) (pw a k c z : W) (n B : ℕ) (M : Machine) (hp : pw.length≤B) :
    (guardedCall v pw n B M).run (encodeTuple [a,k,c,z]) =
      if allowed v n B a k c z then M.run (encodeTuple (args v pw k c z)) else PMF.pure [] := by
  rw [guardedCall,Machine.run_andThenLin,pre_run _ _ _ _ _ _ _ _ hp,PMF.pure_bind]
  cases h : allowed v n B a k c z
  · simp only [Bool.false_eq_true,ite_false]
    exact run_inner M B [] [] (by simp) (by simp [encodeTuple_cons,encodeTuple_nil,carryLimit])
  · have small := (of_decide_eq_true h).1
    simp [encodeTuple_cons,encodeTuple_nil] at small
    simp only [ite_true]
    apply (run_inner M B _ [true] (by simp) ?_).trans rfl
    cases v <;> simp [args,encodeTuple_cons,encodeTuple_nil,carryLimit] <;> omega

def bound (v : Bool) (pw : W) (n B : ℕ) (M : Machine) :=
  let A := (KM+6*3^42*65*241)*(B+(guardedP (preP v pw n B) B dummy).pcount+2)^2
  let Z := KM*(2*M.time+4+2*(8*(M.time+2)+2)+finishP.pcount+2)^2
  500000*A*(500000*(Carry.onFirstFactor (carryLimit B)*M.cost)*Z)

theorem guardedCall_cost (v : Bool) (pw : W) (n B : ℕ) (M : Machine) :
    (guardedCall v pw n B M).cost ≤ bound v pw n B M := by
  have f := flags v pw n B
  have hp := cost_boundedM_le _ (guarded_shape _ f.1 f.2 B dummy).1 B
  have hz := cost_parseM_le ([1,2] : List (Fin 42)) (show finishP.LoopFree from ⟨trivial,trivial⟩) (M.time+2) (2*M.time+4)
  exact (Machine.cost_andThenLin_le_mul ..).trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hp)
    ((Machine.cost_andThenLin_le_mul ..).trans
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Carry.cost_onFirst_le M _)) hz)))

theorem guardedCall_det (v : Bool) (pw : W) (n B : ℕ) (M : Machine) (hm : M.Deterministic) :
    (guardedCall v pw n B M).Deterministic := by
  apply Carry.deterministic_andThenLin
  · exact deterministic_boundedM _ (guarded_shape _ (flags ..).1 (flags ..).2 ..).2 _
  · apply Carry.deterministic_andThenLin _ _ (Carry.deterministic_onFirst M hm _)
    apply Kit.deterministic_machineC
    exact SchnorrM.SchnorrImpl.cf_seq (cf_rdL ..) (show finishP.CoinFree from rfl)

end Foundations.SigChallengeIDGuard
