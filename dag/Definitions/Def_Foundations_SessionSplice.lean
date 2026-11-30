import Definitions.Def_Foundations_IntersectionOracle
import Definitions.Def_Foundations_CramerShoup_Kit
import Definitions.Def_Foundations_GlueP_Bounded

/-! # Computational replacement of independent honest OPRF sessions
Boneh–Shoup §12.9. A one-session observer receives the raw session transcript.
To test one position in a sequence, the reduction inserts that transcript
between two fixed strings of auxiliary data and invokes the original machine.
The cost counts both strings, their serialization, and the observer's cost.
-/
namespace Foundations.SessionSplice
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP GGMHM
abbrev Wd := List Bool

def insertP (x y : Wd) (N : ℕ) : Prog 42 :=
  putW 41 x ⨾ frmL 41 N [0] ⨾ putW 2 y ⨾ mvL 41 2 y.length
theorem flags (x y : Wd) (N : ℕ) : (insertP x y N).LoopFree ∧ (insertP x y N).CoinFree :=
  ⟨⟨loopFree_putW ..,lf_frmL ..,loopFree_putW ..,lf_mvL ..⟩,
    SchnorrM.SchnorrImpl.cf_seq (coinFree_putW ..) (SchnorrM.SchnorrImpl.cf_seq (cf_frmL ..)
      (SchnorrM.SchnorrImpl.cf_seq (coinFree_putW ..) (cf_mvL ..)))⟩
noncomputable def insertM (x y : Wd) (N : ℕ) := boundedM (insertP x y N) N
def cap (N B : ℕ) := (KM+6*3^42*65*241)*(12*(N+B+1))^2

theorem insert_cost (x y : Wd) (N B : ℕ) (h : x.length+y.length ≤ B) :
    (insertM x y N).cost ≤ cap N B := by
  apply (cost_boundedM_le _ (flags ..).1 _).trans
  apply Nat.mul_le_mul_left; apply Nat.pow_le_pow_left
  simp [insertP,pcount,pcount_putW,pcount_frmL,pcount_mvL];omega
theorem insert_run (x y w : Wd) (N : ℕ) (h : w.length ≤ N) :
    (insertM x y N).run w = PMF.pure (x ++ MultiTapeTM.frame w ++ y) := by
  rw [insertM,run_boundedM _ (flags ..).1 (flags ..).2, List.take_of_length_le (by omega : w.length ≤ N+1)]
  simp only [insertP,run_seq,run_putW]
  rw [run_frmL_full 41 N [0] _ (by decide) (by decide) (by simp [inputStore,h])]
  simp [run_mvL (by decide : (41 : Fin 42) ≠ 2),clrL,inputStore,Function.update_apply,encodeTuple_single,List.append_assoc]

def fits (N : ℕ) (μ : PMF Wd) := ∀ w ∈ μ.support, w.length ≤ N
noncomputable def accept (μ : PMF Wd) := prob μ (· = [true])
def localBits (d : ℕ) (μ ν : PMF Wd) := ∀ D : Machine, IndistBits d D.cost
  (accept (μ.bind D.run)) (accept (ν.bind D.run))

noncomputable def stream {I : Type} (μ : I → PMF Wd) : List I → PMF Wd
  | [] => PMF.pure []
  | i::is => (μ i).bind fun w => (stream μ is).map (MultiTapeTM.frame w ++ ·)
noncomputable def game {I : Type} (μ : I → PMF Wd) (is : List I) (x : Wd) (A : Machine) :=
  (stream μ is).bind fun w => A.run (x++w)

theorem bounded {I : Type} (μ : I → PMF Wd) (N : ℕ) (h : ∀ i, fits N (μ i)) (is : List I) :
    fits (is.length*(2*N+1)) (stream μ is) := by
  intro w hw
  induction is generalizing w with
  | nil => simpa [stream] using (PMF.mem_support_pure_iff [] w).1 hw
  | cons i is ih =>
    obtain ⟨a,ha,hb⟩ := (PMF.mem_support_bind_iff ..).mp hw
    obtain ⟨b,hb2,rfl⟩ := (PMF.mem_support_map_iff ..).mp hb
    have hl := h i a ha
    have hr := ih b hb2
    simp only [List.length_append,length_frame,List.length_cons,Nat.succ_mul is.length];omega

theorem insert_law (x y : Wd) (N : ℕ) (A : Machine) (μ : PMF Wd) (h : fits N μ) :
    μ.bind ((insertM x y N).andThenLin A).run = μ.bind (fun w => A.run (x++MultiTapeTM.frame w++y)) := by
  apply Probability.PMF.bind_congr_on_support
  intro w hw
  rw [Machine.run_andThenLin,insert_run _ _ _ _ (h w hw),PMF.pure_bind]

noncomputable def delta (d N B : ℕ) (A : Machine) :=
  Real.sqrt ((500000*(cap N B : ℝ)*A.cost)/2^d)

theorem one (d N B : ℕ) (x y : Wd) (A : Machine) (μ ν : PMF Wd) (hm : fits N μ) (hn : fits N ν)
    (hl : x.length+y.length ≤ B) (h : localBits d μ ν) :
    |accept (μ.bind (fun w => A.run (x++MultiTapeTM.frame w++y))) -
      accept (ν.bind (fun w => A.run (x++MultiTapeTM.frame w++y)))| ≤ delta d N B A := by
  let D := (insertM x y N).andThenLin A
  have hd : D.cost ≤ 500000*cap N B*A.cost := (Machine.cost_andThenLin_le_mul ..).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (insert_cost _ _ _ _ hl)))
  have hh := h D
  unfold D at hh
  rw [insert_law _ _ _ _ _ hm,insert_law _ _ _ _ _ hn] at hh
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs,le_div_iff₀ (by positivity),mul_comm]
  exact hh.trans (by exact_mod_cast hd)

theorem cons_game {I : Type} (μ : I → PMF Wd) (i : I) (is : List I) (x : Wd) (A : Machine) :
    game μ (i::is) x A = (μ i).bind (fun w => game μ is (x++MultiTapeTM.frame w) A) := by
  simp [game,stream,PMF.bind_bind,PMF.bind_map,Function.comp_def,List.append_assoc]

theorem hybrid {I : Type} (d N B : ℕ) (μ ν : I → PMF Wd)
    (hm : ∀ i, fits N (μ i)) (hn : ∀ i, fits N (ν i)) (h : ∀ i, localBits d (μ i) (ν i))
    (is : List I) (x : Wd) (A : Machine) (hb : x.length+is.length*(2*N+1) ≤ B) :
    |accept (game μ is x A) - accept (game ν is x A)| ≤ is.length*delta d N B A := by
  induction is generalizing x with
  | nil => simp [game,stream]
  | cons i is ih =>
    rw [cons_game,cons_game]
    let mid := (ν i).bind (fun w => game μ is (x++MultiTapeTM.frame w) A)
    have left : |accept ((μ i).bind (fun w => game μ is (x++MultiTapeTM.frame w) A)) - accept mid| ≤ delta d N B A := by
      unfold mid game
      rw [PMF.bind_comm (μ i),PMF.bind_comm (ν i)]
      apply CSKit.abs_outer_bind_sub_le
      intro y hy
      have hy' := bounded μ N hm is y hy
      apply one d N B x y A (μ i) (ν i) (hm i) (hn i) _ (h i)
      simp only [List.length_cons,Nat.succ_mul is.length] at hb;omega
    have right : |accept mid - accept ((ν i).bind (fun w => game ν is (x++MultiTapeTM.frame w) A))| ≤
        is.length*delta d N B A := by
      apply CSKit.abs_outer_bind_sub_le
      intro w hw
      apply ih
      have hw' := hn i w hw
      simp only [List.length_cons,Nat.succ_mul is.length] at hb
      simp only [List.length_append,length_frame];omega
    exact (abs_sub_le _ (accept mid) _).trans ((add_le_add left right).trans_eq (by
      rw [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]))

end Foundations.SessionSplice
