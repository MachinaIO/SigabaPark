import Definitions.Def_Foundations_PRGPar_GlueP
import Definitions.Def_Foundations_PRG_IndexP

/-! # Sampling a bounded hybrid for parallel composition
The index dispatch scans exactly the n active hybrid indices; every other index
uses the final hybrid. The n branches have polynomial total syntax size.
-/
namespace Foundations.PRGParP
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open GGMHM GlueP ElGamalM PRGPar PRGIndexP Lattices.Algo

def initial (L j : ℕ) : Prog 42 :=
  mvL 6 38 (j*L) ⨾ mvL 6 2 L ⨾ putW 7 (List.replicate (j+1) true)

def defaultInit (n : ℕ) : Prog 42 := .prim (.copy 6 38) ⨾ putW 7 (List.replicate n true)

def sampleQ (p : PRG.Params) (n t B : ℕ) : Prog 42 :=
  mvL 20 38 t ⨾ mvL 8 38 (n*p.seedLen) ⨾ select t (initial p.outLen) (defaultInit n) n ⨾ pack p B

def initState (p : PRG.Params) (n j : ℕ) (z seeds u : List Bool) :=
  if j < n then state p (u.take (j*p.outLen) ++ z) (j+1) seeds else state p u n seeds

def sampleF (p : PRG.Params) (n t : ℕ) (z w : List Bool) :=
  initState p n (val (w.take t) % 2^t) z ((w.drop t).take (n*p.seedLen))
    ((w.drop t).drop (n*p.seedLen))

theorem lf_initial (m j : ℕ) : (initial m j).LoopFree :=
  ⟨lf_mvL _ _ _,lf_mvL _ _ _,loopFree_putW _ _⟩

theorem cf_initial (m j : ℕ) : (initial m j).CoinFree := by
  have a := cf_mvL (6 : Fin 42) 38 (j*m)
  have b := cf_mvL (6 : Fin 42) 2 m
  have c := coinFree_putW (7 : Fin 42) (List.replicate (j+1) true)
  simp only [Prog.CoinFree] at *; simp [initial,Prog.coinFreeB, *]

theorem lf_sampleQ (p : PRG.Params) (n t B : ℕ) : (sampleQ p n t B).LoopFree :=
  ⟨lf_mvL _ _ _,lf_mvL _ _ _,lf_select _ (lf_initial _) (show (defaultInit n).LoopFree from ⟨trivial,loopFree_putW _ _⟩) _,lf_pack _ _⟩

theorem cf_sampleQ (p : PRG.Params) (n t B : ℕ) : (sampleQ p n t B).CoinFree := by
  have a := cf_mvL (20 : Fin 42) 38 t
  have b := cf_mvL (8 : Fin 42) 38 (n*p.seedLen)
  have h : (defaultInit n).CoinFree := by simpa [defaultInit,Prog.CoinFree,Prog.coinFreeB] using coinFree_putW (7 : Fin 42) (List.replicate n true)
  have c := cf_select t (cf_initial p.outLen) h n
  have d := cf_pack p B
  simp only [Prog.CoinFree] at *; simp [sampleQ,Prog.coinFreeB, *]

noncomputable def sampMP (p : PRG.Params) (n sb t : ℕ) :=
  parseCM [1,2] (t+(n*p.seedLen+n*p.outLen)) (sampleQ p n t (cap p n sb))
    (cap p n sb) (cap p n sb)

theorem run_sampMP (p : PRG.Params) (n sb t : ℕ) (hn : n ≤ 2^t)
    (z : List Bool) (hz : z.length = p.outLen) :
    (sampMP p n sb t).run (PRG.challengeWord p z) =
      (BitString.uniformList (t+(n*p.seedLen+n*p.outLen))).map (sampleF p n t z) := by
  rw [sampMP,PRG.challengeWord,run_parseCM _ (by unfold Reserved; decide) _ _
    (lf_sampleQ ..) (cf_sampleQ ..) _ _ _ rfl
    (by intro u hu; simp at hu; rcases hu with rfl | rfl <;> unfold cap <;> omega)
    (by rw [StreamCipher.length_encodeTuple_two]; unfold cap; omega)]
  apply Glue.map_congr_supp
  intro coins hc
  have hl := BitString.length_of_mem_support_uniformList hc
  set a := coins.take t with ha
  set c := (coins.drop t).take (n*p.seedLen) with hc'
  set s := (coins.drop t).drop (n*p.seedLen) with hs
  have hla : a.length = t := by simp [ha,hl]
  have hlc : c.length = n*p.seedLen := by simp [hc',hl]
  have hls : s.length = n*p.outLen := by simp [hs,hl]; omega
  have hv : val a % 2^t = val a := Nat.mod_eq_of_lt (hla ▸ val_lt a)
  let S : Store 42 := run (mvL 8 38 (n*p.seedLen)) (run (mvL 20 38 t)
    (Function.update (ld [1,2] [PRG.paramsWord p,z]) 38 coins))
  have e20 : S 20 = a := by simp [S,run_mvL (by decide : (8 : Fin 42) ≠ 38),
    run_mvL (by decide : (20 : Fin 42) ≠ 38),ld,updApp,Function.update_apply,ha]
  have e23 : S 8 = c := by simp [S,run_mvL (by decide : (8 : Fin 42) ≠ 38),
    run_mvL (by decide : (20 : Fin 42) ≠ 38),ld,updApp,Function.update_apply,hc']
  have e38 : S 38 = s := by simp [S,run_mvL (by decide : (8 : Fin 42) ≠ 38),
    run_mvL (by decide : (20 : Fin 42) ≠ 38),ld,updApp,Function.update_apply,hs]
  have e2 : S 2 = z := by simp [S,run_mvL (by decide : (8 : Fin 42) ≠ 38),
    run_mvL (by decide : (20 : Fin 42) ≠ 38),ld,updApp,Function.update_apply]
  have blank : ∀ i : Fin 42, i ∈ ([5,6,7,10,21,22,41] : List (Fin 42)) → S i = [] := by
    intro i hi; simp at hi; rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [S,run_mvL (by decide : (8 : Fin 42) ≠ 38),run_mvL (by decide : (20 : Fin 42) ≠ 38),
        ld,updApp,Function.update_apply]
  have b5 := blank 5 (by decide); have b6 := blank 6 (by decide); have b7 := blank 7 (by decide)
  have b10 := blank 10 (by decide); have b41 := blank 41 (by decide)
  simp only [sampleQ,run_seq,sampleF]
  change run (pack _ _) (run (select t (initial p.outLen) (defaultInit n) n) S) 41 =
    initState p n (val a % 2^t) z c s
  rw [hv,run_select _ _ _ _ _ (by rw [e20,hla]) (blank _ (by decide)) (blank _ (by decide)) hn,e20]
  by_cases hj : val a < n
  · rw [if_pos hj,initial,run_seq,run_mvL (by decide),run_seq,run_mvL (by decide),
      run_putW]
    rw [run_pack _ _ _ (by simp [Function.update_apply,b5]) (by simp [Function.update_apply,b10])
      (by simp [Function.update_apply,b41]) (by
        have hmul := Nat.mul_le_mul_right p.outLen (Nat.min_le_right (val a) n); simp [Function.update_apply,b6,e2,e23,e38,hlc,hls,hz]; unfold cap; omega)]
    simp [Function.update_apply,b6,e2,e23,e38,initState,hj,state,List.take_of_length_le hz.le]
  · rw [if_neg hj,defaultInit,run_seq,run_prim,run_putW]
    simp only [Prim.apply]
    rw [run_pack _ _ _ (by simp [Function.update_apply,b5]) (by simp [Function.update_apply,b10])
      (by simp [Function.update_apply,b41]) (by
        simp [Function.update_apply,b7,e38,e23,hlc,hls]; unfold cap; omega)]
    simp [Function.update_apply,b7,e23,e38,initState,hj,state]

end Foundations.PRGParP
