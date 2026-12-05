import Definitions.Def_Foundations_RandomNonceChallengeTape

namespace Foundations.RandomNonceResponseTape
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GGMHM GlueP ElGamalM NonceSealTape RevocationTree

def argsP (N : ℕ) (pw : W) : Prog 42 :=
  putW 5 pw ⨾ frmL 6 (width N) [5,1,3] ⨾ frmL 41 (width N) [6,2,4]

theorem shapes (N : ℕ) (pw : W) : (argsP N pw).LoopFree ∧ (argsP N pw).CoinFree :=
  ⟨⟨loopFree_putW ..,lf_frmL ..,lf_frmL ..⟩,
   Bool.and_eq_true_iff.mpr ⟨coinFree_putW ..,Bool.and_eq_true_iff.mpr ⟨cf_frmL ..,cf_frmL ..⟩⟩⟩
noncomputable def argsM (N : ℕ) (pw : W) := parseM [1,2,3,4] (argsP N pw) (width N) (width N)
theorem args_law (N : ℕ) (pw k f m z : W) (hp : pw.length≤N) (hk : k.length≤N) (hf : f.length≤N)
    (hm : m.length≤N) (hz : z.length≤N) :
    (argsM N pw).run (encodeTuple [k,f,m,z])=PMF.pure (encodeTuple [encodeTuple [pw,k,m],f,z]) := by
  rw [argsM,run_parseM _ (by unfold Reserved;decide) _ (shapes ..).1 (shapes ..).2 _ _ _ rfl
    (by intro x hx;simp at hx;rcases hx with rfl|rfl|rfl|rfl <;> simp [width] <;> omega)
    (by simp [GGM.length_encodeTuple',width];omega)]
  congr 1
  simp only [argsP,run_seq,run_putW]
  rw [run_frmL_full 6 (width N) [5,1,3] _ (by decide) (by decide) (by
    intro i hi;simp at hi;rcases hi with rfl|rfl|rfl <;> simp [Function.update_apply,ld,updApp,width] <;> omega)]
  rw [run_frmL_full 41 (width N) [6,2,4] _ (by decide) (by decide) (by
    intro i hi;simp at hi;rcases hi with rfl|rfl|rfl <;> simp [Function.update_apply,ld,updApp,clrL,GGM.length_encodeTuple',width] <;> omega)]
  simp [Function.update_apply,ld,updApp,clrL]

def endP (N : ℕ) : Prog 42 :=
  .ifBlank 2 (.prim (.clear 5)) (frmL 5 (width N) [3,1]) ⨾ frmL 41 (width N) [5,6]
theorem flags (N : ℕ) : (endP N).LoopFree ∧ (endP N).CoinFree :=
  ⟨⟨⟨trivial,lf_frmL ..⟩,lf_frmL ..⟩,Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,cf_frmL ..⟩,cf_frmL ..⟩⟩
noncomputable def endM (N : ℕ) := parseM [1,2,3] (endP N) (width N) (width N)
def publish (f c z : W) : W := if f=[] then [] else encodeTuple [z,c]
theorem end_law (N : ℕ) (c f z : W) (hc : c.length≤N) (hf : f.length≤N) (hz : z.length≤N) :
    (endM N).run (encodeTuple [c,f,z])=PMF.pure (encodeTuple [publish f c z,[]]) := by
  rw [endM,run_parseM _ (by unfold Reserved;decide) _ (flags _).1 (flags _).2 _ _ _ rfl
    (by intro x hx;simp at hx;rcases hx with rfl|rfl|rfl <;> simp [width] <;> omega)
    (by simp [GGM.length_encodeTuple',width];omega)]
  congr 1
  simp only [endP,run_seq,run_ifBlank,ld,updApp,Function.update_apply,List.nil_append]
  by_cases e : f=[]
  · simp only [e,if_pos rfl,run_prim,Prim.apply]
    rw [run_frmL_full 41 (width N) [5,6] _ (by decide) (by decide) (by
      intro i hi;simp at hi;rcases hi with rfl|rfl <;> simp [Function.update_apply,width])]
    simp [e,Function.update_apply,clrL,publish]
  · simp [e,Function.update_apply] 
    rw [run_frmL_full 5 (width N) [3,1] _ (by decide) (by decide) (by
      intro i hi;simp at hi;rcases hi with rfl|rfl <;> simp [Function.update_apply,width] <;> omega)]
    rw [run_frmL_full 41 (width N) [5,6] _ (by decide) (by decide) (by
      intro i hi;simp at hi;rcases hi with rfl|rfl <;> simp [Function.update_apply,clrL,GGM.length_encodeTuple',width] <;> omega)]
    simp [e,publish,Function.update_apply,clrL]

noncomputable def post (E : Cipher.Params) (J : Impl Cipher.sig) (N : ℕ) :=
  Carry.carry (argsM N (Cipher.paramsWord E)) (Call.single (J.machine Cipher.Alg.enc)) (endM N) (width N)

theorem law (E : Cipher.Params) (J : Impl Cipher.sig) (N : ℕ) (key f m z : W)
    (hp : (Cipher.paramsWord E).length≤N) (hk : key.length≤N) (hf : f.length≤N)
    (hm : m.length≤N) (hz : z.length≤N) (ht : (J.machine Cipher.Alg.enc).time≤N) :
    (post E J N).run (encodeTuple [key,f,m,z]) =
      (Cipher.enc E J key m).map (fun c => encodeTuple [publish f c z,[]]) := by
  rw [post,Carry.run_carry_tuple _ _ _ _ _ _ [f,z] (args_law N _ _ _ _ _ hp hk hf hm hz)
    (by simp [GGM.length_encodeTuple',width];omega)]
  have e : (Call.single (J.machine Cipher.Alg.enc)).run (encodeTuple [Cipher.paramsWord E,key,m]) =
      Cipher.enc E J key m := by simp [Call.single_run,Cipher.enc,Glue.out1_eq_map J Cipher.Alg.enc rfl]
  rw [e,←PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro w hw
  exact end_law N w f z ((ElGamalR.length_out1_le J Cipher.Alg.enc _ _ w hw).trans ht) hf hz

def budget (N e : ℕ) := 250000000000*glueBudget N*glueBudget N*Carry.onFirstFactor (width N)*Call.singleCost e
theorem cost (E : Cipher.Params) (J : Impl Cipher.sig) (N : ℕ) (hp : (Cipher.paramsWord E).length≤N) :
    (post E J N).cost≤budget N (J.machine Cipher.Alg.enc).cost := by
  have ha : (argsM N (Cipher.paramsWord E)).cost≤glueBudget N := by
    apply (cost_parseM_le _ (shapes ..).1 _ _).trans
    apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
    simp [argsP,pcount,pcount_putW,pcount_frmL,width];omega
  have he : (endM N).cost≤glueBudget N := by
    apply (cost_parseM_le _ (flags ..).1 _ _).trans
    apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
    simp [endP,pcount,pcount_frmL,width];omega
  apply (Carry.cost_carry_le ..).trans
  unfold budget Carry.carryFactor
  gcongr
  exact Call.single_cost ..

end Foundations.RandomNonceResponseTape
