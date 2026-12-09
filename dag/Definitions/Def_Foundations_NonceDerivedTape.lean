import Definitions.Def_Foundations_DistinctECBMachine
import Definitions.Def_Foundations_NonceCipher

/-! Boneh–Shoup 5.5.1. The adapter parses the public parameters, master key,
payload and nonce, and carries the payload while the evaluator computes its key. -/
namespace Foundations.NonceDerivedTape
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing GlueP GGMHM RevocationTree

abbrev W := List Bool
def route (pw : W) (N : ℕ) : Prog 42 :=
  putW 3 pw ⨾ frmL 7 N [3,10,12] ⨾ frmL 41 N [7,11]

theorem flags (pw : W) (N : ℕ) : (route pw N).LoopFree ∧ (route pw N).CoinFree := by
  have h₀ := coinFree_putW (3 : Fin 42) pw
  have h₁ := cf_frmL (7 : Fin 42) N [3,10,12]
  have h₂ := cf_frmL (41 : Fin 42) N [7,11]
  simp only [Prog.CoinFree] at *
  simp [route,Prog.LoopFree,Prog.coinFreeB,loopFree_putW,lf_frmL, *]

noncomputable def prep (pw : W) (N : ℕ) := parseM [9,10,11,12] (route pw N) N N

theorem prep_run (pw pp k x v : W) (N : ℕ)
    (h : (encodeTuple [pp,k,x,v]).length ≤ N) (hp : (encodeTuple [pw,k,v]).length ≤ N) :
    (prep pw N).run (encodeTuple [pp,k,x,v]) = PMF.pure (encodeTuple [encodeTuple [pw,k,v],x]) := by
  have h₁ := h
  have h₂ := hp
  simp only [encodeTuple_cons,encodeTuple_nil,List.length_append,length_frame,List.length_nil] at h₁ h₂
  rw [prep,run_parseM _ (by unfold Reserved;decide) _ (flags ..).1 (flags ..).2 _ _ _ rfl (by simp;omega) h,
    route,run_seq,run_seq,run_putW]
  rw [run_frmL_full 7 N [3,10,12] _ (by decide) (by decide) (by simp [Function.update_apply,ld,updApp];omega)]
  rw [run_frmL_full 41 N [7,11] _ (by decide) (by decide) (by simp [clrL,Function.update_apply,ld,updApp];omega)]
  simp [clrL,Function.update_apply,ld,updApp]

def prepBound (pw : W) (N : ℕ) := KM*(70*N + pw.length + 60)^2

theorem prep_cost (pw : W) (N : ℕ) : (prep pw N).cost ≤ prepBound pw N := by
  apply (cost_parseM_le _ (flags ..).1 _ _).trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  simp only [route,pcount,pcount_putW,pcount_frmL,List.length_cons,List.length_nil]
  omega

noncomputable def machine (pwF pwE : W) (N : ℕ) (F E : Machine) :=
  Carry.carry (prep pwF N) (Call.single F)
    ((Call.addM (MultiTapeTM.frame pwE) N).andThenLin E) N

private theorem detP (P : Prog 42) (hc : P.CoinFree) (n : ℕ) : (pM P n).Deterministic :=
  Kit.deterministic_machineC (.prog P) hc _ _ _

theorem deterministic (pwF pwE : W) (N : ℕ) (F E : Machine) (hf : F.Deterministic) (he : E.Deterministic) :
    (machine pwF pwE N F E).Deterministic := by
  apply Carry.deterministic_carry
  · apply Kit.deterministic_machineC (.prog _) _ 0 41 N
    exact Bool.and_eq_true_iff.mpr ⟨cf_rdL ..,(flags ..).2⟩
  · apply Carry.deterministic_andThenLin _ _ hf
    exact detP _ (ElGamalM.cf_dec1P ..) _
  · exact Carry.deterministic_andThenLin _ _ (deterministic_boundedM _ (Call.add_cf ..) _) he

def budget (pwF pwE : W) (N f e : ℕ) :=
  250000000000*prepBound pwF N*(500000*Call.addCost (MultiTapeTM.frame pwE).length N*e)*
    Carry.onFirstFactor N*Call.singleCost f

theorem cost (pwF pwE : W) (N : ℕ) (F E : Machine) :
    (machine pwF pwE N F E).cost ≤ budget pwF pwE N F.cost E.cost := by
  apply (Carry.cost_carry_le ..).trans
  unfold Carry.carryFactor budget
  exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ (prep_cost ..))
    ((Machine.cost_andThenLin_le_mul ..).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Call.add_cost ..)))))) (Call.single_cost ..)

theorem run (pwF pwE pp k x v : W) (N : ℕ) (F E : Machine) (y : W)
    (hi : (encodeTuple [pp,k,x,v]).length ≤ N) (hf : (encodeTuple [pwF,k,v]).length ≤ N)
    (hc : (encodeTuple [encodeTuple [pwF,k,v],x]).length ≤ N)
    (hy : (Call.single F).run (encodeTuple [pwF,k,v]) = PMF.pure y)
    (he : (encodeTuple [y,x]).length ≤ N) :
    (machine pwF pwE N F E).run (encodeTuple [pp,k,x,v]) = E.run (encodeTuple [pwE,y,x]) := by
  rw [machine,Carry.run_carry_tuple _ _ _ _ _ _ _ (prep_run _ _ _ _ _ _ hi hf) hc,hy,PMF.pure_bind,
    Machine.run_andThenLin,Call.add_run _ _ _ he,PMF.pure_bind]
  rfl

end Foundations.NonceDerivedTape
