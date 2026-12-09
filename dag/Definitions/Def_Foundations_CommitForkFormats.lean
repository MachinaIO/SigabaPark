import Definitions.Def_Foundations_GlueP
import Definitions.Def_Foundations_CommitReadTape
import Definitions.Def_Foundations_ElGamal_Reduction

/-! Tape formatters for the two continuations of a cheating coin-flip sender.
The first copies the saved sender state. The second exchanges the first
opening with that state. The last assembles the binding-game transcript. -/
namespace Foundations.CommitFork
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP GGMHM
def fmtBudget (N : ℕ) := KM*(120*N+120)^2
def cap (B : ℕ) := 10*(B+1)

def duplicateP (N : ℕ) : Prog 42 := .prim (.copy 3 2) ⨾ frmL 41 N [2,3,1]
noncomputable def duplicate (N : ℕ) := parseM [1,2] (duplicateP N) N N
theorem duplicateFlags (N : ℕ) : (duplicateP N).LoopFree ∧ (duplicateP N).CoinFree :=
  ⟨⟨trivial,lf_frmL ..⟩,by simpa [duplicateP,CoinFree,coinFreeB] using cf_frmL 41 N [2,3,1]⟩
theorem duplicate_cost (N : ℕ) : (duplicate N).cost ≤ fmtBudget N := by
  apply (cost_parseM_le _ (duplicateFlags N).1 N N).trans
  apply Nat.mul_le_mul_left; apply Nat.pow_le_pow_left
  simp [duplicateP,pcount,pcount_frmL]; omega
theorem duplicate_law (B : ℕ) (c st : List Bool) (hc : c.length ≤ B) (hst : st.length ≤ B) :
    (duplicate (cap B)).run (encodeTuple [c,st]) = PMF.pure (encodeTuple [st,st,c]) := by
  rw [duplicate,run_parseM _ (by unfold Reserved;decide) _ (duplicateFlags ..).1 (duplicateFlags ..).2 _ _ _ rfl
    (by simp [cap]; omega) (by simp [encodeTuple_cons,encodeTuple_nil,length_frame,cap]; omega)]
  simp only [duplicateP,run_seq,run_prim,Prim.apply]
  rw [run_frmL 41 _ [2,3,1] _ (by decide) (by decide) (by simp [ld,updApp,cap]; omega)]
  simp [ld,updApp]

def exchangeP (N : ℕ) : Prog 42 := frmL 41 N [2,1,3]
noncomputable def exchange (N : ℕ) := parseM [1,2,3] (exchangeP N) N N
theorem exchangeFlags (N : ℕ) : (exchangeP N).LoopFree ∧ (exchangeP N).CoinFree :=
  ⟨lf_frmL ..,cf_frmL ..⟩
theorem exchange_cost (N : ℕ) : (exchange N).cost ≤ fmtBudget N := by
  apply (cost_parseM_le _ (exchangeFlags N).1 N N).trans
  apply Nat.mul_le_mul_left; apply Nat.pow_le_pow_left
  simp [exchangeP,pcount,pcount_frmL]; omega
theorem exchange_law (B : ℕ) (u st c : List Bool) (hu : u.length ≤ B) (hst : st.length ≤ B) (hc : c.length ≤ B) :
    (exchange (cap B)).run (encodeTuple [u,st,c]) = PMF.pure (encodeTuple [st,u,c]) := by
  rw [exchange,run_parseM _ (by unfold Reserved;decide) _ (exchangeFlags ..).1 (exchangeFlags ..).2 _ _ _ rfl
    (by simp [cap]; omega) (by simp [encodeTuple_cons,encodeTuple_nil,length_frame,cap]; omega)]
  unfold exchangeP
  rw [run_frmL 41 _ [2,1,3] _ (by decide) (by decide) (by simp [ld,updApp,cap]; omega)]
  simp [ld,updApp]

def finishP (N : ℕ) : Prog 42 := putW 4 [false] ⨾ putW 5 [true] ⨾ frmL 41 N [3,4,2,5,1]
noncomputable def finish (N : ℕ) := parseM [1,2,3] (finishP N) N N
theorem finishFlags (N : ℕ) : (finishP N).LoopFree ∧ (finishP N).CoinFree :=
  ⟨⟨loopFree_putW ..,loopFree_putW ..,lf_frmL ..⟩,by
    have h := cf_frmL 41 N [3,4,2,5,1]
    simpa [finishP,putW,CoinFree,coinFreeB] using h⟩
theorem finish_cost (N : ℕ) : (finish N).cost ≤ fmtBudget N := by
  apply (cost_parseM_le _ (finishFlags N).1 N N).trans
  apply Nat.mul_le_mul_left; apply Nat.pow_le_pow_left
  simp [finishP,pcount,pcount_frmL]; omega
theorem finish_law (B : ℕ) (v u c : List Bool) (hv : v.length ≤ B) (hu : u.length ≤ B) (hc : c.length ≤ B) :
    (finish (cap B)).run (encodeTuple [v,u,c]) = PMF.pure (encodeTuple [c,[false],u,[true],v]) := by
  rw [finish,run_parseM _ (by unfold Reserved;decide) _ (finishFlags ..).1 (finishFlags ..).2 _ _ _ rfl
    (by simp [cap]; omega) (by simp [encodeTuple_cons,encodeTuple_nil,length_frame,cap]; omega)]
  simp only [finishP,run_seq,run_putW]
  rw [run_frmL 41 _ [3,4,2,5,1] _ (by decide) (by decide) (by simp [ld,updApp,cap]; omega)]
  simp [ld,updApp]
end Foundations.CommitFork
