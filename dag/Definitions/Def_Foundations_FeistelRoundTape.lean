import Definitions.Def_Foundations_NonceDerivedTape
import Definitions.Def_Foundations_FeistelThreeGame

namespace Foundations.FeistelRoundTape
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP GGMHM RevocationTree

abbrev W := List Bool
def pre (pw : W) (B : ℕ) : Prog 42 :=
  putW 3 pw ⨾ .prim (.copy 4 9) ⨾ .prim (.copy 5 13) ⨾ frmL 7 B [3,4,5] ⨾ frmL 41 B [7,10,11,9,13,12]
def post (B : ℕ) : Prog 42 := .prim (.carry OTP.xorOp 14 9) ⨾ frmL 41 B [10,11,12,13,14]

theorem pre_flags (pw : W) (B : ℕ) : (pre pw B).LoopFree ∧ (pre pw B).CoinFree := by
  have h := coinFree_putW (3 : Fin 42) pw
  have h₁ := cf_frmL (7 : Fin 42) B [3,4,5]
  have h₂ := cf_frmL (41 : Fin 42) B [7,10,11,9,13,12]
  simp only [Prog.CoinFree] at *
  simp [pre,Prog.LoopFree,Prog.coinFreeB,loopFree_putW,lf_frmL, *]

theorem post_flags (B : ℕ) : (post B).LoopFree ∧ (post B).CoinFree :=
  ⟨⟨trivial,lf_frmL ..⟩, cf_frmL ..⟩

noncomputable def preM (pw : W) (B : ℕ) := parseM [9,10,11,12,13] (pre pw B) B B
noncomputable def postM (B : ℕ) := parseM [9,10,11,12,13,14] (post B) B B

theorem pre_run (pw a b c l r : W) (B : ℕ) (hi : (encodeTuple [a,b,c,l,r]).length ≤ B)
    (hg : (encodeTuple [pw,a,r]).length ≤ B) :
    (preM pw B).run (encodeTuple [a,b,c,l,r]) = PMF.pure (encodeTuple [encodeTuple [pw,a,r],b,c,a,r,l]) := by
  have h₁ := hi
  have h₂ := hg
  simp only [encodeTuple_cons,encodeTuple_nil,List.length_append,length_frame,List.length_nil] at h₁ h₂
  rw [preM,run_parseM _ (by unfold Reserved;decide) _ (pre_flags ..).1 (pre_flags ..).2 _ _ _ rfl (by simp;omega) hi]
  simp only [pre,run_seq,run_putW,run_prim,Prim.apply]
  rw [run_frmL_full 7 B [3,4,5] _ (by decide) (by decide) (by simp [Function.update_apply,ld,updApp];omega)]
  rw [run_frmL_full 41 B [7,10,11,9,13,12] _ (by decide) (by decide) (by simp [clrL,Function.update_apply,ld,updApp];omega)]
  simp [clrL,Function.update_apply,ld,updApp]

theorem post_run (y b c a r l : W) (B : ℕ) (hi : (encodeTuple [y,b,c,a,r,l]).length ≤ B) :
    (postM B).run (encodeTuple [y,b,c,a,r,l]) = PMF.pure (encodeTuple [b,c,a,r,OTP.xorWord l y]) := by
  have h₁ := hi
  simp only [encodeTuple_cons,encodeTuple_nil,List.length_append,length_frame,List.length_nil] at h₁
  rw [postM,run_parseM _ (by unfold Reserved;decide) _ (post_flags ..).1 (post_flags ..).2 _ _ _ rfl (by simp;omega) hi]
  simp only [post,run_seq,run_prim,Prim.apply]
  rw [run_frmL 41 B [10,11,12,13,14] _ (by decide) (by decide) (by simp [Function.update_apply,ld,updApp,length_carryOp];omega)]
  simp [Function.update_apply,ld,updApp,OTP.xorWord]

def B (s k n : ℕ) := 32*((PRF.paramsWord (FeistelThreeGame.params s k n)).length+k+n+1)
noncomputable def machine (s k n : ℕ) (I : Impl PRF.sig) :=
  let m := B s k n
  Carry.carry (preM (PRF.paramsWord (FeistelThreeGame.params s k n)) m) (Call.single (I.machine PRF.Alg.eval)) (postM m) m

theorem law (s k n : ℕ) (I : Impl PRF.sig) (hf : PRF.WellFormed (FeistelThreeGame.params s k n) I)
    (a b c : BitString k) (l r : BitString n) :
    (machine s k n I).run (encodeTuple [PRF.funWord a,PRF.funWord b,PRF.funWord c,PRF.funWord l,PRF.funWord r]) =
      PMF.pure (encodeTuple [PRF.funWord b,PRF.funWord c,PRF.funWord a,PRF.funWord r,
        PRF.funWord (l + FeistelThreeGame.round s k n I a r)]) := by
  let F := FeistelThreeGame.params s k n
  let y := FeistelThreeGame.round s k n I a r
  have hr := (PRFOutputBlocks.Generator.evaluator_run F I (PRF.funWord a) (PRF.funWord r)).trans
    (FeistelThreeGame.round_run s k n I hf a r)
  have xor_eq : OTP.xorWord (PRF.funWord l) (PRF.funWord y) = PRF.funWord (l+y) := by
    have h := CBC.wordFun_xorWord_funWord (PRF.funWord l) (PRF.funWord_length l) y
    rw [PRF.wordFun_funWord,add_comm] at h
    rw [← h]
    have hl : (OTP.xorWord (PRF.funWord l) (PRF.funWord y)).length = n := by simp [PRF.funWord]
    exact (hl ▸ PRF.funWord_wordFun _).symm
  rw [machine,Carry.run_carry_tuple _ _ _ _ _ _ _ (pre_run _ _ _ _ _ _ _ (by
    simp [B,GGM.length_encodeTuple',PRF.funWord_length];omega) (by
    simp [B,GGM.length_encodeTuple',PRF.funWord_length];omega)) (by
    simp [B,GGM.length_encodeTuple',PRF.funWord_length];omega)]
  change (Call.single (I.machine PRF.Alg.eval)).run (encodeTuple [PRF.paramsWord (FeistelThreeGame.params s k n),PRF.funWord a,PRF.funWord r]) = PMF.pure (PRF.funWord y) at hr
  rw [hr,PMF.pure_bind,
    post_run _ _ _ _ _ _ _ (by simp [B,GGM.length_encodeTuple',PRF.funWord_length];omega),xor_eq]

private theorem detP (P : Prog 42) (hc : P.CoinFree) (n : ℕ) : (pM P n).Deterministic :=
  Kit.deterministic_machineC (.prog P) hc _ _ _

theorem det (s k n : ℕ) (I : Impl PRF.sig) : (machine s k n I).Deterministic := by
  apply Carry.deterministic_carry
  · apply detP
    exact Bool.and_eq_true_iff.mpr ⟨cf_rdL ..,(pre_flags ..).2⟩
  · exact Carry.deterministic_andThenLin _ _ (I.deterministic _ rfl) (detP _ (ElGamalM.cf_dec1P ..) _)
  · apply detP
    exact Bool.and_eq_true_iff.mpr ⟨cf_rdL ..,(post_flags ..).2⟩

def routeBound (pw : W) (m : ℕ) := KM*(130*m+pw.length+100)^2
def budget (s k n f : ℕ) :=
  let m := B s k n
  let C := routeBound (PRF.paramsWord (FeistelThreeGame.params s k n)) m
  250000000000*C*C*Carry.onFirstFactor m*Call.singleCost f

theorem cost (s k n : ℕ) (I : Impl PRF.sig) :
    (machine s k n I).cost ≤ budget s k n (I.machine PRF.Alg.eval).cost := by
  let pw := PRF.paramsWord (FeistelThreeGame.params s k n)
  let m := B s k n
  have hp : (preM pw m).cost ≤ routeBound pw m := by
    apply (cost_parseM_le _ (pre_flags ..).1 _ _).trans
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_left
    simp only [pre,pcount,pcount_putW,pcount_frmL,List.length_cons,List.length_nil]
    omega
  have hq : (postM m).cost ≤ routeBound pw m := by
    apply (cost_parseM_le _ (post_flags ..).1 _ _).trans
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_left
    simp only [post,pcount,pcount_frmL,List.length_cons,List.length_nil]
    omega
  exact (Carry.cost_carry_le ..).trans (Nat.mul_le_mul (Nat.mul_le_mul_right _
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ hp) hq)) (Call.single_cost ..))

end Foundations.FeistelRoundTape
