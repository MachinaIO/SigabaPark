import Definitions.Def_Foundations_CipherFixedQuery
import Definitions.Def_Foundations_MachineKit
import SigabaNeoStd.Machines.Prog.Lookup
import SigabaNeoStd.Machines.Compose.LinCost
import CslibFrontier.Probability.PMF.Map

/-! Fixed-output tests for semantic-security reductions. The test writes one
specified output word, compares it with the guessing machine's output, and
accepts on equality. All program counts are polynomial in the word lengths. -/
namespace Foundations.CipherFixedQuery
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Cslib.Probability.PMF

def eqProg (w : List Bool) : Prog 3 := putW 1 w ⨾ .prim (.eq 0 1 2)
noncomputable def eqTest (w : List Bool) (n : ℕ) := (eqProg w).toMachine 0 2 n

theorem eq_run (w x : List Bool) (n : ℕ) (h : x.length ≤ n) :
    (eqTest w n).run x = PMF.pure [decide (x=w)] := by
  have hf : (eqProg w).WF := ⟨wf_putW ..,trivial⟩
  have hc : (eqProg w).CoinFree := by
    simpa [eqProg,CoinFree,coinFreeB] using coinFree_putW (k := 3) 1 w
  rw [eqTest,run_toMachine _ hf _ _ _ _ h,law_eq_run_of_coinFree _ hc,PMF.pure_map]
  simp [eqProg,run_seq,run_prim,run_putW,Prim.apply,inputStore]

def eqBudget (l n : ℕ) :=
  let c := l+2
  let s := 60*l+76
  2*n+2+c*(2*(n+c)+5)+(2*(n+c)+2)+6*s*3^3*Machine.entryBits 3 s 0

theorem eq_cost (w : List Bool) (n : ℕ) : (eqTest w n).cost ≤ eqBudget w.length n := by
  have hf : (eqProg w).LoopFree := ⟨loopFree_putW ..,trivial⟩
  have pc : (eqProg w).pcount = w.length+2 := by simp [eqProg,pcount]
  have ht := timeBound_le_pcount _ hf n
  have hl := lenBound_le_pcount _ hf n
  have sizeW (v : List Bool) : (putW (k := 3) 1 v).size = 60*v.length+36 := by
    induction v with
    | nil => rfl
    | cons b w ih => simp [putW,size,Prim.pad,ih]; omega
  have sz : (eqProg w).size+4 = 60*w.length+76 := by simp [eqProg,size,Prim.pad,sizeW]
  rw [pc] at ht hl
  simp only [eqTest,cost_toMachine,totalTime,sz,pow_zero,Nat.mul_one,eqBudget]
  omega

theorem post_mass (μ : PMF (List Bool)) (A : Machine) (w : List Bool) :
    (A.andThenLin (eqTest w A.time)).acceptProb μ = ((μ.bind A.run) w).toReal := by
  rw [Machine.acceptProb_andThenLin]
  unfold Machine.acceptProb
  have e : (μ.bind A.run).bind (eqTest w A.time).run =
      (μ.bind A.run).map (fun x => [decide (x=w)]) := by
    apply bind_congr_on_support
    intro x hx
    obtain ⟨v,_,hv⟩ := (PMF.mem_support_bind_iff ..).mp hx
    exact eq_run w _ _ (ElGamalR.length_le_time_of_mem_run A v x hv)
  rw [e,← PMF.toOuterMeasure_apply_singleton,PMF.toOuterMeasure_map_apply]
  have h : (fun x : List Bool => [decide (x=w)]) ⁻¹' {[true]} = {w} := by ext x; simp
  rw [h,PMF.toOuterMeasure_apply_singleton]

noncomputable def wordError (p : Cipher.Params) (im : Impl Cipher.sig) (L l : ℕ) (A : Machine) : ℝ :=
  Real.sqrt ((factor im L : ℝ)*(500000*A.cost*(eqBudget l A.time : ℝ))/2^p.secBits)

theorem outcome_gap (p : Cipher.Params) (im : Impl Cipher.sig) (hs : Cipher.SemanticallySecure p im)
    (m₀ m₁ w : List Bool) (h₀ : Cipher.IsMsg p m₀) (h₁ : Cipher.IsMsg p m₁)
    (hl : m₀.length = m₁.length) (A : Machine) :
    |(((Cipher.cipherLaw p im m₀).bind A.run) w).toReal -
      (((Cipher.cipherLaw p im m₁).bind A.run) w).toReal| ≤ wordError p im m₀.length w.length A := by
  have h := pointwise p im hs m₀ m₁ h₀ h₁ hl (A.andThenLin (eqTest w A.time))
  simp only [post_mass] at h
  apply h.trans
  unfold wordError
  apply Real.sqrt_le_sqrt
  gcongr
  have hc := Machine.cost_andThenLin_le_mul A (eqTest w A.time)
  exact_mod_cast hc.trans (Nat.mul_le_mul_left _ (eq_cost w A.time))
end Foundations.CipherFixedQuery
