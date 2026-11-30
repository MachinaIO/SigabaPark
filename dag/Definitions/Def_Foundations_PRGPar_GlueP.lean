import Definitions.Def_Foundations_PRGSeq_SampleP
import Definitions.Def_Foundations_Impl_PRGParallel_LoopMachines

/-!
# Parallel PRG state machine

A state holds the accumulated output, a unary count of generator outputs to skip,
and the unused seed bits. The first frame is the next generator call. The hybrid
sampler supplies the uniform outputPrefix and challenge block in the initial accumulator.
-/
set_option linter.unusedSimpArgs false
namespace Foundations.PRGParP
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GGMHM GlueP ElGamalM PRGPar

def state (p : PRG.Params) (a : List Bool) (skip : ℕ) (seeds : List Bool) :=
  encodeTuple [encodeTuple [PRG.paramsWord p,seeds.take p.seedLen],a,List.replicate skip true,seeds]

def cap (p : PRG.Params) (n sb : ℕ) :=
  32*((PRG.paramsWord p).length + (PRG.paramsWord (parParams p n sb)).length +
    (n*p.seedLen+p.seedLen) + (n*p.outLen+p.outLen) + n + 1)

def pack (p : PRG.Params) (B : ℕ) : Prog 42 :=
  putW 3 (PRG.paramsWord p) ⨾ .prim (.copy 4 8) ⨾ mvL 5 4 p.seedLen ⨾
    frmL 10 B [3,5] ⨾ frmL 41 B [10,6,7,8]

theorem lf_pack (p : PRG.Params) (B : ℕ) : (pack p B).LoopFree :=
  ⟨loopFree_putW _ _,trivial,lf_mvL _ _ _,lf_frmL _ _ _,lf_frmL _ _ _⟩

theorem cf_pack (p : PRG.Params) (B : ℕ) : (pack p B).CoinFree := by
  have a := coinFree_putW (3 : Fin 42) (PRG.paramsWord p)
  have b := cf_mvL (5 : Fin 42) 4 p.seedLen
  have c := cf_frmL 10 B [3,5]
  have d := cf_frmL 41 B [10,6,7,8]
  simp only [Prog.CoinFree] at *; simp [pack,Prog.coinFreeB, *]

theorem run_pack (p : PRG.Params) (B : ℕ) (s : Store 42)
    (h5 : s 5 = []) (h10 : s 10 = []) (h41 : s 41 = [])
    (hB : 2*((PRG.paramsWord p).length + p.seedLen + (s 6).length + (s 7).length + (s 8).length)+3 ≤ B) :
    run (pack p B) s 41 =
      encodeTuple [encodeTuple [PRG.paramsWord p,(s 8).take p.seedLen],s 6,s 7,s 8] := by
  simp only [pack,run_seq,run_putW,run_prim,Prim.apply,run_mvL (by decide : (5 : Fin 42) ≠ 4)]
  rw [run_frmL_full 10 B [3,5] _ (by decide) (by decide) (by
    intro i hi; simp at hi; rcases hi with rfl | rfl <;> simp [Function.update_apply,h5] <;> omega)]
  rw [run_frmL 41 B [10,6,7,8] _ (by decide) (by decide) (by
    intro i hi; simp at hi; rcases hi with rfl | rfl | rfl | rfl <;>
      simp [Function.update_apply,clrL,h5,h10,GGM.length_encodeTuple'] <;> omega)]
  simp [Function.update_apply,clrL,h5,h10,h41]

def prepQ (p : PRG.Params) (B : ℕ) : Prog 42 := .prim (.copy 8 2) ⨾ pack p B

def stepQ (p : PRG.Params) (B : ℕ) : Prog 42 :=
  (.ifBlank 7 (rdN 6 1 39 B) (.prim (.tail 7))) ⨾ dropL 8 p.seedLen ⨾ pack p B

def finQ (w : Option (List Bool)) (B : ℕ) : Prog 42 :=
  match w with
  | none => frmL 41 B [6]
  | some v => putW 3 v ⨾ frmL 41 B [3,6]

theorem lf_stepQ (p : PRG.Params) (B : ℕ) : (stepQ p B).LoopFree :=
  ⟨⟨lf_rdN _ _ _ _,trivial⟩,lf_dropL _ _,lf_pack _ _⟩

theorem cf_stepQ (p : PRG.Params) (B : ℕ) : (stepQ p B).CoinFree := by
  have a := cf_rdN (6 : Fin 42) 1 39 B
  have b := cf_dropL (8 : Fin 42) p.seedLen
  have c := cf_pack p B
  simp only [Prog.CoinFree] at *; simp [stepQ,Prog.coinFreeB, *]

theorem lf_prepQ (p : PRG.Params) (B : ℕ) : (prepQ p B).LoopFree := ⟨trivial,lf_pack _ _⟩

theorem cf_prepQ (p : PRG.Params) (B : ℕ) : (prepQ p B).CoinFree := by
  simpa [prepQ,Prog.CoinFree,Prog.coinFreeB] using cf_pack p B

theorem lf_finQ (w : Option (List Bool)) (B : ℕ) : (finQ w B).LoopFree := by
  cases w with
  | none => exact lf_frmL _ _ _
  | some _ => exact ⟨loopFree_putW _ _,lf_frmL _ _ _⟩

theorem cf_finQ (w : Option (List Bool)) (B : ℕ) : (finQ w B).CoinFree := by
  cases w with
  | none => exact cf_frmL _ _ _
  | some w =>
    have h := coinFree_putW (3 : Fin 42) w
    have h' := cf_frmL 41 B [3,6]
    simp only [Prog.CoinFree] at *; simp [finQ,Prog.coinFreeB, *]

def ins : List (Fin 42) := [1,6,7,8]
noncomputable def mach (Q : Prog 42) (B : ℕ) := parseM ins Q B B

theorem deterministic_mach {Q : Prog 42} (hc : Q.CoinFree) (B : ℕ) : (mach Q B).Deterministic :=
  Kit.deterministic_machineC (.prog (parseP ins Q B)) (by
    change (parseP ins Q B).CoinFree
    have h := cf_rdL (0 : Fin 42) 39 B ins
    simp only [Prog.CoinFree] at *; simp [parseP,Prog.coinFreeB, *]) _ _ _

theorem run_mach {Q : Prog 42} (hl : Q.LoopFree) (hc : Q.CoinFree) (B : ℕ) (v a k s : List Bool)
    (hb : 2*(v.length+a.length+k.length+s.length)+4 ≤ B) :
    (mach Q B).run (encodeTuple [v,a,k,s]) = PMF.pure (run Q (ld ins [v,a,k,s]) 41) := by
  apply run_parseM _ (by unfold ins Reserved; decide) _ hl hc _ _ _ rfl
  · intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> omega
  · simp [GGM.length_encodeTuple']; omega

noncomputable def prepMP (p : PRG.Params) (n sb : ℕ) :=
  PRGSeqP.mach (prepQ p (cap p n sb)) (cap p n sb)

noncomputable def stepMP (p : PRG.Params) (n sb : ℕ) := mach (stepQ p (cap p n sb)) (cap p n sb)

def outputPrefix (p : PRG.Params) (n sb : ℕ) (adv : Bool) :=
  if adv then some (PRG.paramsWord (parParams p n sb)) else none

noncomputable def finMP (p : PRG.Params) (n sb : ℕ) (adv : Bool) :=
  mach (finQ (outputPrefix p n sb adv) (cap p n sb)) (cap p n sb)

theorem run_prepMP (p : PRG.Params) (n sb : ℕ) (s : List Bool) (hs : s.length = n*p.seedLen) :
    (prepMP p n sb).run (encodeTuple [PRG.paramsWord (parParams p n sb),s]) =
      PMF.pure (state p [] 0 s) := by
  rw [prepMP, PRGSeqP.run_mach (lf_prepQ ..) (cf_prepQ ..) _ _ _ (by unfold cap; omega)]
  simp only [prepQ,run_seq,run_prim,Prim.apply]
  rw [run_pack _ _ _ (by simp [ld,updApp,Function.update_apply])
    (by simp [ld,updApp,Function.update_apply]) (by simp [ld,updApp,Function.update_apply])
    (by simp [ld,updApp,Function.update_apply]; unfold cap; omega)]
  simp [ld,updApp,Function.update_apply,state]

theorem run_stepMP (p : PRG.Params) (n sb k : ℕ) (a s y : List Bool)
    (ha : a.length ≤ n*p.outLen) (hs : s.length ≤ n*p.seedLen) (hy : y.length = p.outLen)
    (hk : k ≤ n) :
    (stepMP p n sb).run (encodeTuple [MultiTapeTM.frame y,a,List.replicate k true,s]) =
      PMF.pure (state p (if k = 0 then a++y else a) (k-1) (s.drop p.seedLen)) := by
  have hb : cap p n sb = 32*((PRG.paramsWord p).length + (PRG.paramsWord (parParams p n sb)).length +
      (n*p.seedLen+p.seedLen) + (n*p.outLen+p.outLen) + n + 1) := by simp [cap,Nat.succ_mul]
  rw [stepMP,run_mach (lf_stepQ ..) (cf_stepQ ..) _ _ _ _ _ (by simp [Prog.length_frame,hb]; omega)]
  simp only [stepQ,run_seq,run_dropL,run_ifBlank]
  cases k with
  | zero =>
    rw [if_pos (by simp [ins,ld,updApp,Function.update_apply]),run_rdN (by decide) (by decide) (by decide)
      y [] _ _ (by simp [ins,ld,updApp,Function.update_apply]) (by simp [ins,ld,updApp,Function.update_apply]) (by omega)]
    rw [run_pack _ _ _ (by simp [ins,ld,updApp,Function.update_apply]) (by simp [ins,ld,updApp,Function.update_apply])
      (by simp [ins,ld,updApp,Function.update_apply]) (by simp [ins,ld,updApp,Function.update_apply,hb]; omega)]
    simp [state,ins,ld,updApp,Function.update_apply]
  | succ k =>
    rw [if_neg (by simp [ins,ld,updApp,Function.update_apply]),run_prim]
    simp only [Prim.apply]
    rw [run_pack _ _ _ (by simp [ins,ld,updApp,Function.update_apply]) (by simp [ins,ld,updApp,Function.update_apply])
      (by simp [ins,ld,updApp,Function.update_apply]) (by simp [ins,ld,updApp,Function.update_apply,hb]; omega)]
    simp [state,ins,ld,updApp,Function.update_apply,List.replicate_succ]

theorem run_finMP (p : PRG.Params) (n sb : ℕ) (adv : Bool) (a : List Bool)
    (ha : a.length ≤ n*p.outLen) :
    (finMP p n sb adv).run (state p a 0 []) = PMF.pure
      (if adv then PRG.challengeWord (parParams p n sb) a else encodeTuple [a]) := by
  unfold finMP state
  rw [run_mach (lf_finQ ..) (cf_finQ ..) _ _ _ _ _ (by
    simp [GGM.length_encodeTuple',cap,Nat.succ_mul]; omega)]
  cases adv
  · simp only [outputPrefix,Bool.false_eq_true,if_false,finQ]
    rw [run_frmL 41 _ [6] _ (by decide) (by decide) (by
      intro i hi; simp at hi; subst i; simp [ins,ld,updApp,Function.update_apply,cap,Nat.succ_mul]; omega)]
    simp [ins,ld,updApp,Function.update_apply]
  · simp only [outputPrefix,if_true,finQ,run_seq,run_putW]
    rw [run_frmL 41 _ [3,6] _ (by decide) (by decide) (by
      intro i hi; simp at hi; rcases hi with rfl | rfl <;>
        simp [ins,ld,updApp,Function.update_apply,cap,Nat.succ_mul] <;> omega)]
    simp [PRG.challengeWord,ins,ld,updApp,Function.update_apply]

end Foundations.PRGParP
