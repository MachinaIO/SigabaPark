import Definitions.Def_Foundations_RSARevealSamplePost
/-! # Exact survival probability of the full masked RSA retry table
Even when multiple slots use the same multiplier, the machine samples them
independently. The joint event is precisely the test at the inverter's gate. -/
namespace Foundations.RSARevealJointTimeout
open SigabaNeo Cslib
abbrev W := List Bool
def ok (r : W) := decide (r≠[])
def clean (rs : List W) := decide ([]∉rs)
theorem one (mu : PMF W) :
    ((mu.map ok) true).toReal=1-((mu.map RSARevealRetryMachine.decode) none).toReal := by
  classical
  have same : (mu.map ok) false=(mu.map RSARevealRetryMachine.decode) none := by
    rw [PMF.map_apply,PMF.map_apply];congr 1;funext r;cases r <;> simp [ok,RSARevealRetryMachine.decode]
  have hs := (mu.map ok).tsum_coe
  rw [tsum_fintype,Fintype.sum_bool] at hs
  have real:=congrArg ENNReal.toReal hs
  rw [ENNReal.toReal_add (PMF.apply_ne_top _ true) (PMF.apply_ne_top _ false),ENNReal.toReal_one] at real
  rw [←same];linarith
theorem product (M : Machine) (args : List W) (s : ℝ) (single : ∀ x∈args,((M.run x).map ok true).toReal=s) :
    (((RevocationTree.Batch.allCalls M args).map clean) true).toReal=s^args.length := by
  induction args with
  | nil => simp [RevocationTree.Batch.allCalls,clean,PMF.pure_map,PMF.pure_apply]
  | cons x xs ih =>
    let P:=(M.run x).map ok
    let B:=(RevocationTree.Batch.allCalls M xs).map clean
    have eq : (RevocationTree.Batch.allCalls M (x::xs)).map clean=P.bind (fun a => if a then B else PMF.pure false) := by
      dsimp only [P];rw [RevocationTree.Batch.allCalls,PMF.map_bind,PMF.bind_map]
      congr 1;funext r
      cases r with
      | nil => simp [Function.comp_def,PMF.map_comp,ok,clean];exact PMF.map_const .. 
      | cons a r => simp [Function.comp_def,PMF.map_comp,ok,clean,B];rfl
    rw [eq,PMF.bind_apply,tsum_fintype,Fintype.sum_bool]
    simp only [ite_true,Bool.false_eq_true,ite_false,show (PMF.pure false) true=0 by simp [PMF.pure_apply],mul_zero,add_zero,zero_add,ENNReal.toReal_mul]
    rw [show (P true).toReal=s from single x (.head _),show (B true).toReal=s^xs.length from ih (fun z hz =>single z (.tail _ hz))]
    simp [pow_succ,Nat.add_comm,mul_comm]

theorem survival {n : ℕ} [NeZero n] (l e T : ℕ) (hl : 0<l) (hn : 1<n) (hw : n<2^(2*l))
    (hb : RSARevealRange.bound l<n) (hbound : n≤4*RSARevealRange.bound l) (u : (ZMod n)ˣ)
    (perm : ∀ a : (ZMod n)ˣ,Function.Bijective (RSARevealRange.image e a)) (ms : List Bool) :
    let M:=RSARevealRetryMachine.machine (2*l) e (RSARevealRange.bound l) T
    let args:=ms.map (RSARevealTableMachine.argWord (2*l) n (u:ZMod n).val)
    (((RevocationTree.Batch.allCalls M args).map clean) true).toReal=(1-(3/4:ℝ)^T)^ms.length := by
  dsimp only
  rw [←List.length_map (f:=RSARevealTableMachine.argWord (2*l) n (u:ZMod n).val) (as:=ms)]
  apply product;intro x hx;obtain ⟨m,hm,rfl⟩:=List.mem_map.mp hx
  rw [one];congr 1
  cases m
  · simpa [RSARevealTableMachine.argWord,ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt hn] using
      RSARevealRetryMachine.timeout l e T hl hn hw hb hbound (1 : (ZMod n)ˣ) (perm 1)
  · exact RSARevealRetryMachine.timeout l e T hl hn hw hb hbound u (perm u)
end Foundations.RSARevealJointTimeout
