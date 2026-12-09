import Definitions.Def_Foundations_KeyedMachineCompose
import Definitions.Def_Foundations_BlockTagStages

/-! # Rejecting malformed word lengths around a closed hash evaluator
A length-indexed scan marks valid requests before the hash call. A rejected
request returns a fixed invalid host word independently of the hash output. -/
namespace Foundations.LengthGateRelay
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open GlueP ElGamalM GGMHM
open KeyedRelayPacket (W)

def flag (lens : Finset ℕ) (i : ℕ) : W := if i ∈ lens then [true] else []
def finish (lens : Finset ℕ) (T i : ℕ) : Prog 42 :=
  frmL 41 T [0] ⨾ NumberKit.emitW 41 (MultiTapeTM.frame (flag lens i))

def scan (lens : Finset ℕ) (T : ℕ) : ℕ → ℕ → Prog 42
  | i,0 => finish lens T i
  | i,f+1 => .ifBlank 4 (finish lens T i) (.prim (.tail 4) ⨾ scan lens T (i+1) f)

def pre (lens : Finset ℕ) (T : ℕ) : Prog 42 := .prim (.copy 4 0) ⨾ scan lens T 0 T

theorem flags (lens : Finset ℕ) (T : ℕ) : (pre lens T).LoopFree ∧ (pre lens T).CoinFree := by
  have last (i : ℕ) : (finish lens T i).LoopFree ∧ (finish lens T i).CoinFree :=
    ⟨⟨lf_frmL ..,DHM.lf_emitW ..⟩,SchnorrM.SchnorrImpl.cf_seq (cf_frmL ..) (NumberKit.coinFree_emitW ..)⟩
  have step (i f : ℕ) : (scan lens T i f).LoopFree ∧ (scan lens T i f).CoinFree := by
    induction f generalizing i with
    | zero => exact last i
    | succ f ih =>
      refine ⟨⟨(last i).1,trivial,(ih (i+1)).1⟩,?_⟩
      simpa only [scan,Prog.CoinFree,Prog.coinFreeB,Bool.true_and,Bool.and_eq_true] using And.intro (last i).2 (ih (i+1)).2
  exact ⟨⟨trivial,(step 0 T).1⟩,SchnorrM.SchnorrImpl.cf_seq rfl (step 0 T).2⟩

theorem mark (lens : Finset ℕ) (T : ℕ) (q : W) (hq : q.length ≤ T) :
    (pre lens T).run (inputStore 0 q) 41=encodeTuple [q,flag lens q.length] := by
  let s := inputStore (0:Fin 42) q
  have go (i f : ℕ) (x : W) (hx : x.length ≤ f) : (scan lens T i f).run (Function.update s 4 x) 41 =
      encodeTuple [q,flag lens (i+x.length)] := by
    have last (j : ℕ) : (finish lens T j).run (Function.update s 4 []) 41=encodeTuple [q,flag lens j] := by
      rw [finish,run_seq,NumberKit.run_emitW,Function.update_self,run_frmL 41 T [0] _ (by decide)
        (by decide) (by intro z hz;simp at hz;subst z;simpa [s,inputStore] using hq)]
      simp [s,inputStore,encodeTuple_cons,encodeTuple_nil]
    induction f generalizing i x with
    | zero => obtain rfl : x=[] := List.length_eq_zero_iff.mp (by omega);simpa [scan] using last i
    | succ f ih =>
      rw [scan,run_ifBlank]
      cases x with
      | nil => simpa using last i
      | cons a x =>
        simp only [Function.update_self,List.cons_ne_nil,↓reduceIte,run_seq,run_prim,Prim.apply,
          List.tail_cons,Function.update_idem]
        rw [ih _ _ (by simpa using hx)];simp [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
  simpa [pre,run_seq,run_prim,Prim.apply,s,inputStore] using go 0 T q hq

def post (bad : W) : Prog 42 := .ifBit 2 (.prim (.copy 41 1)) (putW 41 bad)

theorem post_flags (bad : W) : (post bad).LoopFree ∧ (post bad).CoinFree :=
  ⟨⟨trivial,loopFree_putW ..⟩,by simpa [post,CoinFree,coinFreeB] using coinFree_putW (41:Fin 42) bad⟩

noncomputable def machine (lens : Finset ℕ) (T : ℕ) (bad : W) (M : Machine) :=
  Carry.carry (boundedM (pre lens T) T) M
    (parseM [1,2] (post bad) (M.time+2) (2*M.time+4)) (2*T+4)

theorem law (lens : Finset ℕ) (T : ℕ) (bad : W) (M : Machine) (e : W → W)
    (valid : ∀ q : W,q.length ∈ lens → M.run q=PMF.pure (e q)) (q : W) (hq : q.length ≤ T) :
    (machine lens T bad M).run q=PMF.pure (if q.length ∈ lens then e q else bad) := by
  let f := flag lens q.length
  have fl : f.length ≤ 1 := by dsimp [f,flag];split <;> decide
  have hpre : (boundedM (pre lens T) T).run q=PMF.pure (encodeTuple [q,f]) := by
    rw [run_boundedM _ (flags ..).1 (flags ..).2,List.take_of_length_le (by omega),mark _ _ q hq]
  rw [machine,Carry.run_carry_tuple _ _ _ _ q q [f] hpre (by rw [PRFMAC.length_two];omega)]
  have out (y : W) (hy : y ∈ (M.run q).support) :
      (parseM [1,2] (post bad) (M.time+2) (2*M.time+4)).run (encodeTuple [y,f]) =
        PMF.pure (if q.length ∈ lens then y else bad) := by
    have yl := MLoop.length_le_time_of_mem_run _ _ _ hy
    rw [run_parseM _ (by unfold Reserved;decide) _ (post_flags ..).1 (post_flags ..).2 _ _ _ rfl
      (by intro a ha;simp at ha;rcases ha with rfl|rfl <;> omega) (by rw [PRFMAC.length_two];omega)]
    by_cases h : q.length ∈ lens <;> simp [post,run_ifBit,ld,updApp,f,flag,h,hd,run_prim,Prim.apply,run_putW]
  by_cases h : q.length ∈ lens
  · rw [valid q h,PMF.pure_bind,if_pos h]
    simpa [h] using out (e q) (by simp [valid q h])
  · rw [if_neg h,←PMF.bind_const (M.run q) (PMF.pure bad)]
    apply Probability.PMF.bind_congr_on_support
    intro y hy;simpa [h] using out y hy

end Foundations.LengthGateRelay
