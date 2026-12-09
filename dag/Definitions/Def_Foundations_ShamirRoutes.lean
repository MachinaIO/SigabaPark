import Definitions.Def_Foundations_AccumulatorRaw
import Definitions.Def_Foundations_ShamirQuotient

/-! # Compiled argument routing for Shamir's trick, Theorem 10.6, p. 416 -/
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace Foundations.ShamirRoutes
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Turing
open GlueP GGMHM ElGamalM

/-- Copy from i, then append the raw bits or one framed word to o. -/
def write (fr : Bool) (o i : Fin 42) (N : ℕ) : Prog 42 :=
  .prim (.copy 40 i) ⨾ (if fr then frmN o 40 N else mvL o 40 N)

theorem lf_write (fr : Bool) (o i : Fin 42) (N : ℕ) : (write fr o i N).LoopFree := by
  cases fr <;> exact ⟨trivial,by first | apply lf_mvL | apply lf_frmN⟩

theorem cf_write (fr : Bool) (o i : Fin 42) (N : ℕ) : (write fr o i N).CoinFree := by
  cases fr
  · exact SchnorrM.SchnorrImpl.cf_seq rfl (cf_mvL ..)
  · exact SchnorrM.SchnorrImpl.cf_seq rfl (cf_frmN ..)

theorem pc_write (fr : Bool) (o i : Fin 42) (N : ℕ) : (write fr o i N).pcount ≤ 5*N+3 := by
  cases fr <;> simp [write,pcount,pcount_mvL,pcount_frmN] <;> omega

theorem run_write (fr : Bool) (o i : Fin 42) (N : ℕ) (s : Store 42) (ho : o ≠ 40)
    (hz : s 40 = []) (hl : (s i).length ≤ N) :
    run (write fr o i N) s =
      Function.update s o (s o ++ (if fr then MultiTapeTM.frame (s i) else s i)) := by
  have clear (w a : List Bool) :
      Function.update (Function.update (Function.update s 40 w) o a) 40 [] = Function.update s o a := by
    rw [Function.update_comm ho.symm,Function.update_idem]
    have h : (Function.update s o a) 40 = [] := by simp [ho.symm,hz]
    rw [← h,Function.update_eq_self]
  cases fr
  · simp only [write,Bool.false_eq_true,ite_false,run_seq,run_prim,Prim.apply,run_mvL ho,
      Function.update_self,Function.update_of_ne ho,List.take_of_length_le hl,List.drop_eq_nil_iff.mpr hl,clear]
  · simp only [write,ite_true,run_seq,run_prim,Prim.apply]
    rw [run_frmN ho N _ (by simpa using hl)]
    simp [ho,clear]

def budget (L W : ℕ) := 240*(L+W+1)
-- compiled stages
def inverseP (L W : ℕ) : Prog 42 :=
  write false 10 3 (budget L W) ⨾
  write false 10 2 (budget L W) ⨾
  write true 41 10 (budget L W) ⨾
  write true 41 1 (budget L W) ⨾
  write true 41 2 (budget L W) ⨾
  write true 41 3 (budget L W) ⨾
  write true 41 4 (budget L W) ⨾
  write true 41 5 (budget L W) ⨾
  write true 41 6 (budget L W) ⨾
  write true 41 7 (budget L W)
theorem inverse_flags (L W : ℕ) : (inverseP L W).LoopFree ∧ (inverseP L W).CoinFree := by
  refine ⟨⟨lf_write ..,lf_write ..,lf_write ..,lf_write ..,lf_write ..,lf_write ..,lf_write ..,lf_write ..,lf_write ..,lf_write ..⟩,?_⟩
  exact SchnorrM.SchnorrImpl.cf_seq (cf_write ..) (SchnorrM.SchnorrImpl.cf_seq (cf_write ..) (SchnorrM.SchnorrImpl.cf_seq (cf_write ..) (SchnorrM.SchnorrImpl.cf_seq (cf_write ..) (SchnorrM.SchnorrImpl.cf_seq (cf_write ..) (SchnorrM.SchnorrImpl.cf_seq (cf_write ..) (SchnorrM.SchnorrImpl.cf_seq (cf_write ..) (SchnorrM.SchnorrImpl.cf_seq (cf_write ..) (SchnorrM.SchnorrImpl.cf_seq (cf_write ..) (cf_write ..)))))))))
noncomputable def inverseM (L W : ℕ) := parseM [1,2,3,4,5,6,7] (inverseP L W) (budget L W) (budget L W)
theorem inverse_cost (L W : ℕ) : (inverseM L W).cost ≤ KM*(200*budget L W+200)^2 := by
  apply (cost_parseM_le _ (inverse_flags L W).1 _ _).trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  simp only [inverseP,pcount,write,ite_true,Bool.false_eq_true,ite_false,pcount_mvL,pcount_frmN,DHM.pcount_emitW,List.length_replicate,length_toBits,List.length_cons,List.length_nil]
  unfold budget; omega
def inverseWord (L W : ℕ) (n e f w y sf se : List Bool) := encodeTuple [(f) ++ (e),n,e,f,w,y,sf,se]
theorem inverse_run (L W : ℕ) (n e f w y sf se : List Bool) (nL : n.length = L) (eL : e.length = W) (fL : f.length = W) (wL : w.length = L) (yL : y.length = L) (sfL : sf.length = 1) (seL : se.length = 1) :
    (inverseM L W).run (encodeTuple [n,e,f,w,y,sf,se]) = PMF.pure (inverseWord L W n e f w y sf se) := by
  rw [inverseM,run_parseM [1,2,3,4,5,6,7] (by unfold Reserved;decide) _ (inverse_flags ..).1 (inverse_flags ..).2 _ _ [n,e,f,w,y,sf,se] rfl (by simp (config := {decide := true}) [ld,updApp,Function.update_apply,budget,ShamirQuotient.K,nL,eL,fL,wL,yL,sfL,seL,encodeTuple_cons,encodeTuple_nil] <;> omega) (by simp (config := {decide := true}) [ld,updApp,Function.update_apply,budget,ShamirQuotient.K,nL,eL,fL,wL,yL,sfL,seL,encodeTuple_cons,encodeTuple_nil] <;> omega)]
  apply congrArg PMF.pure
  simp only [inverseP,run_seq]
  rw [run_write false 10 3 (budget L W) _ (by decide) (by simp (config := {decide := true}) [ld,updApp,Function.update_apply]) (by simp (config := {decide := true}) [ld,updApp,Function.update_apply,budget,ShamirQuotient.K,nL,eL,fL,wL,yL,sfL,seL,encodeTuple_cons,encodeTuple_nil] <;> omega)]
  rw [run_write false 10 2 (budget L W) _ (by decide) (by simp (config := {decide := true}) [ld,updApp,Function.update_apply]) (by simp (config := {decide := true}) [ld,updApp,Function.update_apply,budget,ShamirQuotient.K,nL,eL,fL,wL,yL,sfL,seL,encodeTuple_cons,encodeTuple_nil] <;> omega)]
  rw [run_write true 41 10 (budget L W) _ (by decide) (by simp (config := {decide := true}) [ld,updApp,Function.update_apply]) (by simp (config := {decide := true}) [ld,updApp,Function.update_apply,budget,ShamirQuotient.K,nL,eL,fL,wL,yL,sfL,seL,encodeTuple_cons,encodeTuple_nil] <;> omega)]
  rw [run_write true 41 1 (budget L W) _ (by decide) (by simp (config := {decide := true}) [ld,updApp,Function.update_apply]) (by simp (config := {decide := true}) [ld,updApp,Function.update_apply,budget,ShamirQuotient.K,nL,eL,fL,wL,yL,sfL,seL,encodeTuple_cons,encodeTuple_nil] <;> omega)]
  rw [run_write true 41 2 (budget L W) _ (by decide) (by simp (config := {decide := true}) [ld,updApp,Function.update_apply]) (by simp (config := {decide := true}) [ld,updApp,Function.update_apply,budget,ShamirQuotient.K,nL,eL,fL,wL,yL,sfL,seL,encodeTuple_cons,encodeTuple_nil] <;> omega)]
  rw [run_write true 41 3 (budget L W) _ (by decide) (by simp (config := {decide := true}) [ld,updApp,Function.update_apply]) (by simp (config := {decide := true}) [ld,updApp,Function.update_apply,budget,ShamirQuotient.K,nL,eL,fL,wL,yL,sfL,seL,encodeTuple_cons,encodeTuple_nil] <;> omega)]
  rw [run_write true 41 4 (budget L W) _ (by decide) (by simp (config := {decide := true}) [ld,updApp,Function.update_apply]) (by simp (config := {decide := true}) [ld,updApp,Function.update_apply,budget,ShamirQuotient.K,nL,eL,fL,wL,yL,sfL,seL,encodeTuple_cons,encodeTuple_nil] <;> omega)]
  rw [run_write true 41 5 (budget L W) _ (by decide) (by simp (config := {decide := true}) [ld,updApp,Function.update_apply]) (by simp (config := {decide := true}) [ld,updApp,Function.update_apply,budget,ShamirQuotient.K,nL,eL,fL,wL,yL,sfL,seL,encodeTuple_cons,encodeTuple_nil] <;> omega)]
  rw [run_write true 41 6 (budget L W) _ (by decide) (by simp (config := {decide := true}) [ld,updApp,Function.update_apply]) (by simp (config := {decide := true}) [ld,updApp,Function.update_apply,budget,ShamirQuotient.K,nL,eL,fL,wL,yL,sfL,seL,encodeTuple_cons,encodeTuple_nil] <;> omega)]
  rw [run_write true 41 7 (budget L W) _ (by decide) (by simp (config := {decide := true}) [ld,updApp,Function.update_apply]) (by simp (config := {decide := true}) [ld,updApp,Function.update_apply,budget,ShamirQuotient.K,nL,eL,fL,wL,yL,sfL,seL,encodeTuple_cons,encodeTuple_nil] <;> omega)]
  simp (config := {decide := true}) [inverseWord,ld,updApp,Function.update_apply,encodeTuple_cons,encodeTuple_nil,List.append_assoc]

def productP (L W : ℕ) : Prog 42 :=
  NumberKit.emitW 10 (toBits (2*W+1) (2^(2*W))) ⨾
  write false 11 1 (budget L W) ⨾
  NumberKit.emitW 11 (List.replicate (W+1) false) ⨾
  write false 12 4 (budget L W) ⨾
  NumberKit.emitW 12 (List.replicate (W+1) false) ⨾
  NumberKit.emitW 13 ([true]) ⨾
  write true 14 10 (budget L W) ⨾
  write true 14 11 (budget L W) ⨾
  write true 14 12 (budget L W) ⨾
  write true 14 13 (budget L W) ⨾
  write true 41 14 (budget L W) ⨾
  write true 41 3 (budget L W) ⨾
  write true 41 5 (budget L W) ⨾
  write true 41 6 (budget L W) ⨾
  write true 41 2 (budget L W) ⨾
  write true 41 1 (budget L W) ⨾
  write true 41 7 (budget L W) ⨾
  write true 41 8 (budget L W)
theorem product_flags (L W : ℕ) : (productP L W).LoopFree ∧ (productP L W).CoinFree := by
  refine ⟨⟨DHM.lf_emitW ..,lf_write ..,DHM.lf_emitW ..,lf_write ..,DHM.lf_emitW ..,DHM.lf_emitW ..,lf_write ..,lf_write ..,lf_write ..,lf_write ..,lf_write ..,lf_write ..,lf_write ..,lf_write ..,lf_write ..,lf_write ..,lf_write ..,lf_write ..⟩,?_⟩
  exact SchnorrM.SchnorrImpl.cf_seq (NumberKit.coinFree_emitW ..) (SchnorrM.SchnorrImpl.cf_seq (cf_write ..) (SchnorrM.SchnorrImpl.cf_seq (NumberKit.coinFree_emitW ..) (SchnorrM.SchnorrImpl.cf_seq (cf_write ..) (SchnorrM.SchnorrImpl.cf_seq (NumberKit.coinFree_emitW ..) (SchnorrM.SchnorrImpl.cf_seq (NumberKit.coinFree_emitW ..) (SchnorrM.SchnorrImpl.cf_seq (cf_write ..) (SchnorrM.SchnorrImpl.cf_seq (cf_write ..) (SchnorrM.SchnorrImpl.cf_seq (cf_write ..) (SchnorrM.SchnorrImpl.cf_seq (cf_write ..) (SchnorrM.SchnorrImpl.cf_seq (cf_write ..) (SchnorrM.SchnorrImpl.cf_seq (cf_write ..) (SchnorrM.SchnorrImpl.cf_seq (cf_write ..) (SchnorrM.SchnorrImpl.cf_seq (cf_write ..) (SchnorrM.SchnorrImpl.cf_seq (cf_write ..) (SchnorrM.SchnorrImpl.cf_seq (cf_write ..) (SchnorrM.SchnorrImpl.cf_seq (cf_write ..) (cf_write ..)))))))))))))))))
noncomputable def productM (L W : ℕ) := parseM [1,2,3,4,5,6,7,8] (productP L W) (budget L W) (budget L W)
theorem product_cost (L W : ℕ) : (productM L W).cost ≤ KM*(200*budget L W+200)^2 := by
  apply (cost_parseM_le _ (product_flags L W).1 _ _).trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  simp only [productP,pcount,write,ite_true,Bool.false_eq_true,ite_false,pcount_mvL,pcount_frmN,DHM.pcount_emitW,List.length_replicate,length_toBits,List.length_cons,List.length_nil]
  unfold budget; omega
def productWord (L W : ℕ) (t n e f w y sf se : List Bool) := encodeTuple [encodeTuple [toBits (2*W+1) (2^(2*W)),((t) ++ List.replicate (W+1) false),((f) ++ List.replicate (W+1) false),[true]],e,w,y,n,t,sf,se]
theorem product_run (L W : ℕ) (t n e f w y sf se : List Bool) (tL : t.length = W) (nL : n.length = L) (eL : e.length = W) (fL : f.length = W) (wL : w.length = L) (yL : y.length = L) (sfL : sf.length = 1) (seL : se.length = 1) :
    (productM L W).run (encodeTuple [t,n,e,f,w,y,sf,se]) = PMF.pure (productWord L W t n e f w y sf se) := by
  rw [productM,run_parseM [1,2,3,4,5,6,7,8] (by unfold Reserved;decide) _ (product_flags ..).1 (product_flags ..).2 _ _ [t,n,e,f,w,y,sf,se] rfl (by simp (config := {decide := true}) [ld,updApp,Function.update_apply,budget,ShamirQuotient.K,tL,nL,eL,fL,wL,yL,sfL,seL,encodeTuple_cons,encodeTuple_nil] <;> omega) (by simp (config := {decide := true}) [ld,updApp,Function.update_apply,budget,ShamirQuotient.K,tL,nL,eL,fL,wL,yL,sfL,seL,encodeTuple_cons,encodeTuple_nil] <;> omega)]
  apply congrArg PMF.pure
  simp only [productP,run_seq]
  rw [NumberKit.run_emitW 10 (toBits (2*W+1) (2^(2*W)))]
  rw [run_write false 11 1 (budget L W) _ (by decide) (by simp (config := {decide := true}) [ld,updApp,Function.update_apply]) (by simp (config := {decide := true}) [ld,updApp,Function.update_apply,budget,ShamirQuotient.K,tL,nL,eL,fL,wL,yL,sfL,seL,encodeTuple_cons,encodeTuple_nil] <;> omega)]
  rw [NumberKit.run_emitW 11 (List.replicate (W+1) false)]
  rw [run_write false 12 4 (budget L W) _ (by decide) (by simp (config := {decide := true}) [ld,updApp,Function.update_apply]) (by simp (config := {decide := true}) [ld,updApp,Function.update_apply,budget,ShamirQuotient.K,tL,nL,eL,fL,wL,yL,sfL,seL,encodeTuple_cons,encodeTuple_nil] <;> omega)]
  rw [NumberKit.run_emitW 12 (List.replicate (W+1) false)]
  rw [NumberKit.run_emitW 13 ([true])]
  rw [run_write true 14 10 (budget L W) _ (by decide) (by simp (config := {decide := true}) [ld,updApp,Function.update_apply]) (by simp (config := {decide := true}) [ld,updApp,Function.update_apply,budget,ShamirQuotient.K,tL,nL,eL,fL,wL,yL,sfL,seL,encodeTuple_cons,encodeTuple_nil] <;> omega)]
  rw [run_write true 14 11 (budget L W) _ (by decide) (by simp (config := {decide := true}) [ld,updApp,Function.update_apply]) (by simp (config := {decide := true}) [ld,updApp,Function.update_apply,budget,ShamirQuotient.K,tL,nL,eL,fL,wL,yL,sfL,seL,encodeTuple_cons,encodeTuple_nil] <;> omega)]
  rw [run_write true 14 12 (budget L W) _ (by decide) (by simp (config := {decide := true}) [ld,updApp,Function.update_apply]) (by simp (config := {decide := true}) [ld,updApp,Function.update_apply,budget,ShamirQuotient.K,tL,nL,eL,fL,wL,yL,sfL,seL,encodeTuple_cons,encodeTuple_nil] <;> omega)]
  rw [run_write true 14 13 (budget L W) _ (by decide) (by simp (config := {decide := true}) [ld,updApp,Function.update_apply]) (by simp (config := {decide := true}) [ld,updApp,Function.update_apply,budget,ShamirQuotient.K,tL,nL,eL,fL,wL,yL,sfL,seL,encodeTuple_cons,encodeTuple_nil] <;> omega)]
  rw [run_write true 41 14 (budget L W) _ (by decide) (by simp (config := {decide := true}) [ld,updApp,Function.update_apply]) (by simp (config := {decide := true}) [ld,updApp,Function.update_apply,budget,ShamirQuotient.K,tL,nL,eL,fL,wL,yL,sfL,seL,encodeTuple_cons,encodeTuple_nil] <;> omega)]
  rw [run_write true 41 3 (budget L W) _ (by decide) (by simp (config := {decide := true}) [ld,updApp,Function.update_apply]) (by simp (config := {decide := true}) [ld,updApp,Function.update_apply,budget,ShamirQuotient.K,tL,nL,eL,fL,wL,yL,sfL,seL,encodeTuple_cons,encodeTuple_nil] <;> omega)]
  rw [run_write true 41 5 (budget L W) _ (by decide) (by simp (config := {decide := true}) [ld,updApp,Function.update_apply]) (by simp (config := {decide := true}) [ld,updApp,Function.update_apply,budget,ShamirQuotient.K,tL,nL,eL,fL,wL,yL,sfL,seL,encodeTuple_cons,encodeTuple_nil] <;> omega)]
  rw [run_write true 41 6 (budget L W) _ (by decide) (by simp (config := {decide := true}) [ld,updApp,Function.update_apply]) (by simp (config := {decide := true}) [ld,updApp,Function.update_apply,budget,ShamirQuotient.K,tL,nL,eL,fL,wL,yL,sfL,seL,encodeTuple_cons,encodeTuple_nil] <;> omega)]
  rw [run_write true 41 2 (budget L W) _ (by decide) (by simp (config := {decide := true}) [ld,updApp,Function.update_apply]) (by simp (config := {decide := true}) [ld,updApp,Function.update_apply,budget,ShamirQuotient.K,tL,nL,eL,fL,wL,yL,sfL,seL,encodeTuple_cons,encodeTuple_nil] <;> omega)]
  rw [run_write true 41 1 (budget L W) _ (by decide) (by simp (config := {decide := true}) [ld,updApp,Function.update_apply]) (by simp (config := {decide := true}) [ld,updApp,Function.update_apply,budget,ShamirQuotient.K,tL,nL,eL,fL,wL,yL,sfL,seL,encodeTuple_cons,encodeTuple_nil] <;> omega)]
  rw [run_write true 41 7 (budget L W) _ (by decide) (by simp (config := {decide := true}) [ld,updApp,Function.update_apply]) (by simp (config := {decide := true}) [ld,updApp,Function.update_apply,budget,ShamirQuotient.K,tL,nL,eL,fL,wL,yL,sfL,seL,encodeTuple_cons,encodeTuple_nil] <;> omega)]
  rw [run_write true 41 8 (budget L W) _ (by decide) (by simp (config := {decide := true}) [ld,updApp,Function.update_apply]) (by simp (config := {decide := true}) [ld,updApp,Function.update_apply,budget,ShamirQuotient.K,tL,nL,eL,fL,wL,yL,sfL,seL,encodeTuple_cons,encodeTuple_nil] <;> omega)]
  simp (config := {decide := true}) [productWord,ld,updApp,Function.update_apply,encodeTuple_cons,encodeTuple_nil,List.append_assoc]

def divideP (L W : ℕ) : Prog 42 :=
  write false 10 1 (budget L W) ⨾
  write false 10 2 (budget L W) ⨾
  NumberKit.emitW 10 (List.replicate (W+1) false) ⨾
  write true 41 10 (budget L W) ⨾
  write true 41 3 (budget L W) ⨾
  write true 41 4 (budget L W) ⨾
  write true 41 5 (budget L W) ⨾
  write true 41 6 (budget L W) ⨾
  write true 41 7 (budget L W) ⨾
  write true 41 8 (budget L W)
theorem divide_flags (L W : ℕ) : (divideP L W).LoopFree ∧ (divideP L W).CoinFree := by
  refine ⟨⟨lf_write ..,lf_write ..,DHM.lf_emitW ..,lf_write ..,lf_write ..,lf_write ..,lf_write ..,lf_write ..,lf_write ..,lf_write ..⟩,?_⟩
  exact SchnorrM.SchnorrImpl.cf_seq (cf_write ..) (SchnorrM.SchnorrImpl.cf_seq (cf_write ..) (SchnorrM.SchnorrImpl.cf_seq (NumberKit.coinFree_emitW ..) (SchnorrM.SchnorrImpl.cf_seq (cf_write ..) (SchnorrM.SchnorrImpl.cf_seq (cf_write ..) (SchnorrM.SchnorrImpl.cf_seq (cf_write ..) (SchnorrM.SchnorrImpl.cf_seq (cf_write ..) (SchnorrM.SchnorrImpl.cf_seq (cf_write ..) (SchnorrM.SchnorrImpl.cf_seq (cf_write ..) (cf_write ..)))))))))
noncomputable def divideM (L W : ℕ) := parseM [1,2,3,4,5,6,7,8] (divideP L W) (budget L W) (budget L W)
theorem divide_cost (L W : ℕ) : (divideM L W).cost ≤ KM*(200*budget L W+200)^2 := by
  apply (cost_parseM_le _ (divide_flags L W).1 _ _).trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  simp only [divideP,pcount,write,ite_true,Bool.false_eq_true,ite_false,pcount_mvL,pcount_frmN,DHM.pcount_emitW,List.length_replicate,length_toBits,List.length_cons,List.length_nil]
  unfold budget; omega
def divideWord (L W : ℕ) (r e w y n t sf se : List Bool) := encodeTuple [((r) ++ (e) ++ List.replicate (W+1) false),w,y,n,t,sf,se]
theorem divide_run (L W : ℕ) (r e w y n t sf se : List Bool) (rL : r.length = 2*W+1) (eL : e.length = W) (wL : w.length = L) (yL : y.length = L) (nL : n.length = L) (tL : t.length = W) (sfL : sf.length = 1) (seL : se.length = 1) :
    (divideM L W).run (encodeTuple [r,e,w,y,n,t,sf,se]) = PMF.pure (divideWord L W r e w y n t sf se) := by
  rw [divideM,run_parseM [1,2,3,4,5,6,7,8] (by unfold Reserved;decide) _ (divide_flags ..).1 (divide_flags ..).2 _ _ [r,e,w,y,n,t,sf,se] rfl (by simp (config := {decide := true}) [ld,updApp,Function.update_apply,budget,ShamirQuotient.K,rL,eL,wL,yL,nL,tL,sfL,seL,encodeTuple_cons,encodeTuple_nil] <;> omega) (by simp (config := {decide := true}) [ld,updApp,Function.update_apply,budget,ShamirQuotient.K,rL,eL,wL,yL,nL,tL,sfL,seL,encodeTuple_cons,encodeTuple_nil] <;> omega)]
  apply congrArg PMF.pure
  simp only [divideP,run_seq]
  rw [run_write false 10 1 (budget L W) _ (by decide) (by simp (config := {decide := true}) [ld,updApp,Function.update_apply]) (by simp (config := {decide := true}) [ld,updApp,Function.update_apply,budget,ShamirQuotient.K,rL,eL,wL,yL,nL,tL,sfL,seL,encodeTuple_cons,encodeTuple_nil] <;> omega)]
  rw [run_write false 10 2 (budget L W) _ (by decide) (by simp (config := {decide := true}) [ld,updApp,Function.update_apply]) (by simp (config := {decide := true}) [ld,updApp,Function.update_apply,budget,ShamirQuotient.K,rL,eL,wL,yL,nL,tL,sfL,seL,encodeTuple_cons,encodeTuple_nil] <;> omega)]
  rw [NumberKit.run_emitW 10 (List.replicate (W+1) false)]
  rw [run_write true 41 10 (budget L W) _ (by decide) (by simp (config := {decide := true}) [ld,updApp,Function.update_apply]) (by simp (config := {decide := true}) [ld,updApp,Function.update_apply,budget,ShamirQuotient.K,rL,eL,wL,yL,nL,tL,sfL,seL,encodeTuple_cons,encodeTuple_nil] <;> omega)]
  rw [run_write true 41 3 (budget L W) _ (by decide) (by simp (config := {decide := true}) [ld,updApp,Function.update_apply]) (by simp (config := {decide := true}) [ld,updApp,Function.update_apply,budget,ShamirQuotient.K,rL,eL,wL,yL,nL,tL,sfL,seL,encodeTuple_cons,encodeTuple_nil] <;> omega)]
  rw [run_write true 41 4 (budget L W) _ (by decide) (by simp (config := {decide := true}) [ld,updApp,Function.update_apply]) (by simp (config := {decide := true}) [ld,updApp,Function.update_apply,budget,ShamirQuotient.K,rL,eL,wL,yL,nL,tL,sfL,seL,encodeTuple_cons,encodeTuple_nil] <;> omega)]
  rw [run_write true 41 5 (budget L W) _ (by decide) (by simp (config := {decide := true}) [ld,updApp,Function.update_apply]) (by simp (config := {decide := true}) [ld,updApp,Function.update_apply,budget,ShamirQuotient.K,rL,eL,wL,yL,nL,tL,sfL,seL,encodeTuple_cons,encodeTuple_nil] <;> omega)]
  rw [run_write true 41 6 (budget L W) _ (by decide) (by simp (config := {decide := true}) [ld,updApp,Function.update_apply]) (by simp (config := {decide := true}) [ld,updApp,Function.update_apply,budget,ShamirQuotient.K,rL,eL,wL,yL,nL,tL,sfL,seL,encodeTuple_cons,encodeTuple_nil] <;> omega)]
  rw [run_write true 41 7 (budget L W) _ (by decide) (by simp (config := {decide := true}) [ld,updApp,Function.update_apply]) (by simp (config := {decide := true}) [ld,updApp,Function.update_apply,budget,ShamirQuotient.K,rL,eL,wL,yL,nL,tL,sfL,seL,encodeTuple_cons,encodeTuple_nil] <;> omega)]
  rw [run_write true 41 8 (budget L W) _ (by decide) (by simp (config := {decide := true}) [ld,updApp,Function.update_apply]) (by simp (config := {decide := true}) [ld,updApp,Function.update_apply,budget,ShamirQuotient.K,rL,eL,wL,yL,nL,tL,sfL,seL,encodeTuple_cons,encodeTuple_nil] <;> omega)]
  simp (config := {decide := true}) [divideWord,ld,updApp,Function.update_apply,encodeTuple_cons,encodeTuple_nil,List.append_assoc]

def powerP (L W : ℕ) : Prog 42 :=
  NumberKit.emitW 10 (toBits L 1) ⨾
  write false 12 2 (budget L W) ⨾
  write false 12 4 (budget L W) ⨾
  write true 11 12 (budget L W) ⨾
  write true 11 6 (budget L W) ⨾
  write true 11 2 (budget L W) ⨾
  write true 11 4 (budget L W) ⨾
  write true 11 10 (budget L W) ⨾
  write true 11 5 (budget L W) ⨾
  write true 41 11 (budget L W) ⨾
  write true 41 1 (budget L W) ⨾
  write true 41 3 (budget L W) ⨾
  write true 41 4 (budget L W) ⨾
  write true 41 7 (budget L W)
theorem power_flags (L W : ℕ) : (powerP L W).LoopFree ∧ (powerP L W).CoinFree := by
  refine ⟨⟨DHM.lf_emitW ..,lf_write ..,lf_write ..,lf_write ..,lf_write ..,lf_write ..,lf_write ..,lf_write ..,lf_write ..,lf_write ..,lf_write ..,lf_write ..,lf_write ..,lf_write ..⟩,?_⟩
  exact SchnorrM.SchnorrImpl.cf_seq (NumberKit.coinFree_emitW ..) (SchnorrM.SchnorrImpl.cf_seq (cf_write ..) (SchnorrM.SchnorrImpl.cf_seq (cf_write ..) (SchnorrM.SchnorrImpl.cf_seq (cf_write ..) (SchnorrM.SchnorrImpl.cf_seq (cf_write ..) (SchnorrM.SchnorrImpl.cf_seq (cf_write ..) (SchnorrM.SchnorrImpl.cf_seq (cf_write ..) (SchnorrM.SchnorrImpl.cf_seq (cf_write ..) (SchnorrM.SchnorrImpl.cf_seq (cf_write ..) (SchnorrM.SchnorrImpl.cf_seq (cf_write ..) (SchnorrM.SchnorrImpl.cf_seq (cf_write ..) (SchnorrM.SchnorrImpl.cf_seq (cf_write ..) (SchnorrM.SchnorrImpl.cf_seq (cf_write ..) (cf_write ..)))))))))))))
noncomputable def powerM (L W : ℕ) := parseM [1,2,3,4,5,6,7] (powerP L W) (budget L W) (budget L W)
theorem power_cost (L W : ℕ) : (powerM L W).cost ≤ KM*(200*budget L W+200)^2 := by
  apply (cost_parseM_le _ (power_flags L W).1 _ _).trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  simp only [powerP,pcount,write,ite_true,Bool.false_eq_true,ite_false,pcount_mvL,pcount_frmN,DHM.pcount_emitW,List.length_replicate,length_toBits,List.length_cons,List.length_nil]
  unfold budget; omega
def powerWord (L W : ℕ) (q w y n t sf se : List Bool) := encodeTuple [encodeTuple [(w) ++ (n),sf,w,n,toBits L 1,t],q,y,n,se]
theorem power_run (L W : ℕ) (q w y n t sf se : List Bool) (qL : q.length = ShamirQuotient.K (2*W+1)) (wL : w.length = L) (yL : y.length = L) (nL : n.length = L) (tL : t.length = W) (sfL : sf.length = 1) (seL : se.length = 1) :
    (powerM L W).run (encodeTuple [q,w,y,n,t,sf,se]) = PMF.pure (powerWord L W q w y n t sf se) := by
  rw [powerM,run_parseM [1,2,3,4,5,6,7] (by unfold Reserved;decide) _ (power_flags ..).1 (power_flags ..).2 _ _ [q,w,y,n,t,sf,se] rfl (by simp (config := {decide := true}) [ld,updApp,Function.update_apply,budget,ShamirQuotient.K,qL,wL,yL,nL,tL,sfL,seL,encodeTuple_cons,encodeTuple_nil] <;> omega) (by simp (config := {decide := true}) [ld,updApp,Function.update_apply,budget,ShamirQuotient.K,qL,wL,yL,nL,tL,sfL,seL,encodeTuple_cons,encodeTuple_nil] <;> omega)]
  apply congrArg PMF.pure
  simp only [powerP,run_seq]
  rw [NumberKit.run_emitW 10 (toBits L 1)]
  rw [run_write false 12 2 (budget L W) _ (by decide) (by simp (config := {decide := true}) [ld,updApp,Function.update_apply]) (by simp (config := {decide := true}) [ld,updApp,Function.update_apply,budget,ShamirQuotient.K,qL,wL,yL,nL,tL,sfL,seL,encodeTuple_cons,encodeTuple_nil] <;> omega)]
  rw [run_write false 12 4 (budget L W) _ (by decide) (by simp (config := {decide := true}) [ld,updApp,Function.update_apply]) (by simp (config := {decide := true}) [ld,updApp,Function.update_apply,budget,ShamirQuotient.K,qL,wL,yL,nL,tL,sfL,seL,encodeTuple_cons,encodeTuple_nil] <;> omega)]
  rw [run_write true 11 12 (budget L W) _ (by decide) (by simp (config := {decide := true}) [ld,updApp,Function.update_apply]) (by simp (config := {decide := true}) [ld,updApp,Function.update_apply,budget,ShamirQuotient.K,qL,wL,yL,nL,tL,sfL,seL,encodeTuple_cons,encodeTuple_nil] <;> omega)]
  rw [run_write true 11 6 (budget L W) _ (by decide) (by simp (config := {decide := true}) [ld,updApp,Function.update_apply]) (by simp (config := {decide := true}) [ld,updApp,Function.update_apply,budget,ShamirQuotient.K,qL,wL,yL,nL,tL,sfL,seL,encodeTuple_cons,encodeTuple_nil] <;> omega)]
  rw [run_write true 11 2 (budget L W) _ (by decide) (by simp (config := {decide := true}) [ld,updApp,Function.update_apply]) (by simp (config := {decide := true}) [ld,updApp,Function.update_apply,budget,ShamirQuotient.K,qL,wL,yL,nL,tL,sfL,seL,encodeTuple_cons,encodeTuple_nil] <;> omega)]
  rw [run_write true 11 4 (budget L W) _ (by decide) (by simp (config := {decide := true}) [ld,updApp,Function.update_apply]) (by simp (config := {decide := true}) [ld,updApp,Function.update_apply,budget,ShamirQuotient.K,qL,wL,yL,nL,tL,sfL,seL,encodeTuple_cons,encodeTuple_nil] <;> omega)]
  rw [run_write true 11 10 (budget L W) _ (by decide) (by simp (config := {decide := true}) [ld,updApp,Function.update_apply]) (by simp (config := {decide := true}) [ld,updApp,Function.update_apply,budget,ShamirQuotient.K,qL,wL,yL,nL,tL,sfL,seL,encodeTuple_cons,encodeTuple_nil] <;> omega)]
  rw [run_write true 11 5 (budget L W) _ (by decide) (by simp (config := {decide := true}) [ld,updApp,Function.update_apply]) (by simp (config := {decide := true}) [ld,updApp,Function.update_apply,budget,ShamirQuotient.K,qL,wL,yL,nL,tL,sfL,seL,encodeTuple_cons,encodeTuple_nil] <;> omega)]
  rw [run_write true 41 11 (budget L W) _ (by decide) (by simp (config := {decide := true}) [ld,updApp,Function.update_apply]) (by simp (config := {decide := true}) [ld,updApp,Function.update_apply,budget,ShamirQuotient.K,qL,wL,yL,nL,tL,sfL,seL,encodeTuple_cons,encodeTuple_nil] <;> omega)]
  rw [run_write true 41 1 (budget L W) _ (by decide) (by simp (config := {decide := true}) [ld,updApp,Function.update_apply]) (by simp (config := {decide := true}) [ld,updApp,Function.update_apply,budget,ShamirQuotient.K,qL,wL,yL,nL,tL,sfL,seL,encodeTuple_cons,encodeTuple_nil] <;> omega)]
  rw [run_write true 41 3 (budget L W) _ (by decide) (by simp (config := {decide := true}) [ld,updApp,Function.update_apply]) (by simp (config := {decide := true}) [ld,updApp,Function.update_apply,budget,ShamirQuotient.K,qL,wL,yL,nL,tL,sfL,seL,encodeTuple_cons,encodeTuple_nil] <;> omega)]
  rw [run_write true 41 4 (budget L W) _ (by decide) (by simp (config := {decide := true}) [ld,updApp,Function.update_apply]) (by simp (config := {decide := true}) [ld,updApp,Function.update_apply,budget,ShamirQuotient.K,qL,wL,yL,nL,tL,sfL,seL,encodeTuple_cons,encodeTuple_nil] <;> omega)]
  rw [run_write true 41 7 (budget L W) _ (by decide) (by simp (config := {decide := true}) [ld,updApp,Function.update_apply]) (by simp (config := {decide := true}) [ld,updApp,Function.update_apply,budget,ShamirQuotient.K,qL,wL,yL,nL,tL,sfL,seL,encodeTuple_cons,encodeTuple_nil] <;> omega)]
  simp (config := {decide := true}) [powerWord,ld,updApp,Function.update_apply,encodeTuple_cons,encodeTuple_nil,List.append_assoc]

def finishP (L W : ℕ) : Prog 42 :=
  write false 10 3 (budget L W) ⨾
  write false 10 4 (budget L W) ⨾
  write true 41 10 (budget L W) ⨾
  write true 41 5 (budget L W) ⨾
  write true 41 3 (budget L W) ⨾
  write true 41 4 (budget L W) ⨾
  write true 41 1 (budget L W) ⨾
  write true 41 2 (budget L W)
theorem finish_flags (L W : ℕ) : (finishP L W).LoopFree ∧ (finishP L W).CoinFree := by
  refine ⟨⟨lf_write ..,lf_write ..,lf_write ..,lf_write ..,lf_write ..,lf_write ..,lf_write ..,lf_write ..⟩,?_⟩
  exact SchnorrM.SchnorrImpl.cf_seq (cf_write ..) (SchnorrM.SchnorrImpl.cf_seq (cf_write ..) (SchnorrM.SchnorrImpl.cf_seq (cf_write ..) (SchnorrM.SchnorrImpl.cf_seq (cf_write ..) (SchnorrM.SchnorrImpl.cf_seq (cf_write ..) (SchnorrM.SchnorrImpl.cf_seq (cf_write ..) (SchnorrM.SchnorrImpl.cf_seq (cf_write ..) (cf_write ..)))))))
noncomputable def finishM (L W : ℕ) := parseM [1,2,3,4,5] (finishP L W) (budget L W) (budget L W)
theorem finish_cost (L W : ℕ) : (finishM L W).cost ≤ KM*(200*budget L W+200)^2 := by
  apply (cost_parseM_le _ (finish_flags L W).1 _ _).trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  simp only [finishP,pcount,write,ite_true,Bool.false_eq_true,ite_false,pcount_mvL,pcount_frmN,DHM.pcount_emitW,List.length_replicate,length_toBits,List.length_cons,List.length_nil]
  unfold budget; omega
def finishWord (L W : ℕ) (v q y n se : List Bool) := encodeTuple [(y) ++ (n),se,y,n,v,q]
theorem finish_run (L W : ℕ) (v q y n se : List Bool) (vL : v.length = L) (qL : q.length = ShamirQuotient.K (2*W+1)) (yL : y.length = L) (nL : n.length = L) (seL : se.length = 1) :
    (finishM L W).run (encodeTuple [v,q,y,n,se]) = PMF.pure (finishWord L W v q y n se) := by
  rw [finishM,run_parseM [1,2,3,4,5] (by unfold Reserved;decide) _ (finish_flags ..).1 (finish_flags ..).2 _ _ [v,q,y,n,se] rfl (by simp (config := {decide := true}) [ld,updApp,Function.update_apply,budget,ShamirQuotient.K,vL,qL,yL,nL,seL,encodeTuple_cons,encodeTuple_nil] <;> omega) (by simp (config := {decide := true}) [ld,updApp,Function.update_apply,budget,ShamirQuotient.K,vL,qL,yL,nL,seL,encodeTuple_cons,encodeTuple_nil] <;> omega)]
  apply congrArg PMF.pure
  simp only [finishP,run_seq]
  rw [run_write false 10 3 (budget L W) _ (by decide) (by simp (config := {decide := true}) [ld,updApp,Function.update_apply]) (by simp (config := {decide := true}) [ld,updApp,Function.update_apply,budget,ShamirQuotient.K,vL,qL,yL,nL,seL,encodeTuple_cons,encodeTuple_nil] <;> omega)]
  rw [run_write false 10 4 (budget L W) _ (by decide) (by simp (config := {decide := true}) [ld,updApp,Function.update_apply]) (by simp (config := {decide := true}) [ld,updApp,Function.update_apply,budget,ShamirQuotient.K,vL,qL,yL,nL,seL,encodeTuple_cons,encodeTuple_nil] <;> omega)]
  rw [run_write true 41 10 (budget L W) _ (by decide) (by simp (config := {decide := true}) [ld,updApp,Function.update_apply]) (by simp (config := {decide := true}) [ld,updApp,Function.update_apply,budget,ShamirQuotient.K,vL,qL,yL,nL,seL,encodeTuple_cons,encodeTuple_nil] <;> omega)]
  rw [run_write true 41 5 (budget L W) _ (by decide) (by simp (config := {decide := true}) [ld,updApp,Function.update_apply]) (by simp (config := {decide := true}) [ld,updApp,Function.update_apply,budget,ShamirQuotient.K,vL,qL,yL,nL,seL,encodeTuple_cons,encodeTuple_nil] <;> omega)]
  rw [run_write true 41 3 (budget L W) _ (by decide) (by simp (config := {decide := true}) [ld,updApp,Function.update_apply]) (by simp (config := {decide := true}) [ld,updApp,Function.update_apply,budget,ShamirQuotient.K,vL,qL,yL,nL,seL,encodeTuple_cons,encodeTuple_nil] <;> omega)]
  rw [run_write true 41 4 (budget L W) _ (by decide) (by simp (config := {decide := true}) [ld,updApp,Function.update_apply]) (by simp (config := {decide := true}) [ld,updApp,Function.update_apply,budget,ShamirQuotient.K,vL,qL,yL,nL,seL,encodeTuple_cons,encodeTuple_nil] <;> omega)]
  rw [run_write true 41 1 (budget L W) _ (by decide) (by simp (config := {decide := true}) [ld,updApp,Function.update_apply]) (by simp (config := {decide := true}) [ld,updApp,Function.update_apply,budget,ShamirQuotient.K,vL,qL,yL,nL,seL,encodeTuple_cons,encodeTuple_nil] <;> omega)]
  rw [run_write true 41 2 (budget L W) _ (by decide) (by simp (config := {decide := true}) [ld,updApp,Function.update_apply]) (by simp (config := {decide := true}) [ld,updApp,Function.update_apply,budget,ShamirQuotient.K,vL,qL,yL,nL,seL,encodeTuple_cons,encodeTuple_nil] <;> omega)]
  simp (config := {decide := true}) [finishWord,ld,updApp,Function.update_apply,encodeTuple_cons,encodeTuple_nil,List.append_assoc]

end Foundations.ShamirRoutes
