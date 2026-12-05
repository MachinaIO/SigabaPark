import Definitions.Def_Foundations_IDHostDraw
/-! # Appending a fresh private challenge to the return packet
The same program runs on either branch of the marked-slot relay. -/
namespace Foundations.IDMarkedCoins
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing.MultiTapeTM GGMHM GlueP ElGamalM ShamirRoot
def code (N h : ℕ) : Prog 42 := coinsL 1 37 h ⨾ frmL 41 (N+h) [0,1]
theorem free (N h : ℕ) : (code N h).LoopFree := ⟨lf_coinsL ..,lf_frmL ..⟩
noncomputable def stage (N h : ℕ) : Stage := ⟨pM (code N h) N,_,cost_pM_le _ (free ..) _⟩
theorem run (N h : ℕ) (w : List Bool) (len : w.length≤N) :
    (stage N h).M.run w=(Probability.PMF.uniformOfFintype (IDNamedFork.C h)).map fun c => encodeTuple [w,List.ofFn c] := by
  rw [stage,run_pM_law _ (free ..) _ _ len,code,law_seq,law_coinsL (by decide) _ _ (by simp [inputStore]),
    PMF.bind_map,PMF.map_bind,show BitString.uniformList h=(Probability.PMF.uniformOfFintype (IDNamedFork.C h)).map List.ofFn from rfl,PMF.bind_map,←PMF.bind_pure_comp]
  apply congrArg (PMF.bind _);funext c
  simp only [Function.comp_apply,law_eq_run_of_coinFree _ (cf_frmL ..),PMF.pure_map]
  rw [run_frmL_full _ _ _ _ (by decide) (by decide) (by intro j hj;simp at hj;rcases hj with rfl|rfl <;> simp [inputStore] <;> omega)]
  simp [inputStore,clrL]
theorem bound (N h : ℕ) : (stage N h).bound=KM*(N+(3*h+1+(2*(5*(N+h)+2)+1))+1)^2 := by
  simp [stage,code,pcount,pcount_coinsL,pcount_frmL]
end Foundations.IDMarkedCoins
