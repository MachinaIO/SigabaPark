import Definitions.Def_Foundations_NonceDerivedTape
import Definitions.Def_Foundations_MultiKeyChallenge

namespace Foundations.MultiKeyDrawTape
open SigabaNeo Cslib SigabaNeo.Tape SigabaNeo.Tape.Prog Turing GlueP GGMHM RevocationTree

def B (p : Cipher.Params) := 8*((Cipher.paramsWord p).length+p.keyLen+p.msgLens.sup id+1)

def route (p : Cipher.Params) : Prog 42 :=
  putW 3 (Cipher.paramsWord p) ⨾ frmL 41 (B p) [3,38,11]

theorem flags (p : Cipher.Params) : (route p).LoopFree ∧ (route p).CoinFree := by
  have h := coinFree_putW (3 : Fin 42) (Cipher.paramsWord p)
  have g := cf_frmL (41 : Fin 42) (B p) [3,38,11]
  simp only [Prog.CoinFree] at *
  simp [route,Prog.LoopFree,Prog.coinFreeB,loopFree_putW,lf_frmL, *]

noncomputable def prep (p : Cipher.Params) := parseCM [11] p.keyLen (route p) (B p) (B p)
noncomputable def machine (p : Cipher.Params) (I : Impl Cipher.sig) :=
  (prep p).andThenLin (Call.single (I.machine Cipher.Alg.enc))

theorem law (p : Cipher.Params) (I : Impl Cipher.sig) (m : List Bool) (hm : Cipher.IsMsg p m) :
    (machine p I).run (encodeTuple [m]) = Cipher.cipherLaw p I m := by
  have hl : m.length ≤ p.msgLens.sup id := Finset.le_sup (f := id) hm
  rw [machine,Machine.run_andThenLin,prep,run_parseCM _ (by unfold Reserved;decide) _ _
    (flags p).1 (flags p).2 _ _ _ rfl (by simp [B];omega) (by simp [B,GGM.length_encodeTuple'];omega),
    PMF.bind_map,Cipher.cipherLaw]
  apply Probability.PMF.bind_congr_on_support
  intro k hk
  have hk' := BitString.length_of_mem_support_uniformList hk
  dsimp only [Function.comp_def]
  rw [route,run_seq,run_putW,run_frmL _ _ _ _ (by decide) (by decide) (by
    simp [Function.update_apply,ld,updApp,B];omega)]
  simp only [Function.update_apply,ld,updApp]
  simp [Call.single_run,Cipher.enc,Glue.out1_eq_map I Cipher.Alg.enc rfl]

def budget (p : Cipher.Params) (e : ℕ) :=
  500000*(KM*(50*B p+3*p.keyLen+(Cipher.paramsWord p).length+30)^2)*Call.singleCost e

theorem cost (p : Cipher.Params) (I : Impl Cipher.sig) :
    (machine p I).cost ≤ budget p (I.machine Cipher.Alg.enc).cost := by
  have h : (prep p).cost ≤ KM*(50*B p+3*p.keyLen+(Cipher.paramsWord p).length+30)^2 := by
    apply (cost_parseCM_le _ _ (flags p).1 _ _).trans
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_left
    simp only [route,pcount,pcount_putW,pcount_frmL,List.length_cons,List.length_nil]
    omega
  exact (Machine.cost_andThenLin_le_mul ..).trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ h) (Call.single_cost ..))

end Foundations.MultiKeyDrawTape
