import Definitions.Def_Foundations_MerkleTree_VerifyShape
/-! # Comparing the root of a verifier climb to its retained digest -/
namespace Foundations.MerkleTree.MTV
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MTP MTL MTQ MTS GGMHM GlueP ElGamalM

def answer (b : Bool) : Prog 42 := putW 41 (encodeTuple [encBit b])
def finishCore (n : ℕ) : Prog 42 :=
  .ifBlank 2 (answer false) (.prim (.tail 2) ⨾ frmN 7 2 n ⨾
    rdN 3 1 39 n ⨾ rdN 4 1 39 n ⨾ .prim (.eq 4 7 8) ⨾ .ifBit 8 (answer true) (answer false))

theorem lf_finishCore (n : ℕ) : (finishCore n).LoopFree :=
  ⟨loopFree_putW ..,trivial,lf_frmN ..,lf_rdN ..,lf_rdN ..,trivial,loopFree_putW ..,loopFree_putW ..⟩
theorem cf_finishCore (n : ℕ) : (finishCore n).CoinFree := by
  have a := cf_frmN (7 : Fin 42) 2 n; have b := cf_rdN (3 : Fin 42) 1 39 n
  have c := cf_rdN (4 : Fin 42) 1 39 n
  have d := coinFree_putW (41 : Fin 42) (encodeTuple [encBit false])
  have e := coinFree_putW (41 : Fin 42) (encodeTuple [encBit true])
  simp only [Prog.CoinFree] at *; simp [finishCore,answer,Prog.coinFreeB, *]

noncomputable def finishM (n : ℕ) := parseM [1,2] (finishCore (n+1)) (n+1) n

theorem det_finishM (n : ℕ) : (finishM n).Deterministic := by
  apply Kit.deterministic_machineC (.prog (parseP [1,2] (finishCore (n+1)) (n+1)))
  change (parseP [1,2] (finishCore (n+1)) (n+1)).CoinFree
  have h := cf_finishCore (n+1); have a := cf_rdL (0 : Fin 42) 39 (n+1) [1,2]
  simp only [Prog.CoinFree] at *; simp [parseP,Prog.coinFreeB, *]

theorem finish_parse (n : ℕ) (w tag : List Bool) (hn : (encodeTuple [w,tag]).length ≤ n) :
    (finishM n).run (encodeTuple [w,tag]) = PMF.pure (run (finishCore (n+1)) (ld [1,2] [w,tag]) 41) :=
  run_parseM _ (by unfold Reserved; decide) _ (lf_finishCore _) (cf_finishCore _) _ _ _ rfl
    (fun x hx => by have := (word_le_tuple hx).trans hn; omega) hn

theorem finish_bad (n : ℕ) (w : List Bool) (hn : (encodeTuple [w,[]]).length ≤ n) :
    (finishM n).run (encodeTuple [w,[]]) = PMF.pure (encodeTuple [encBit false]) := by
  rw [finish_parse _ _ _ hn]
  simp [finishCore,run_ifBlank,ld,updApp,Function.update_apply,answer,run_putW]

theorem finish_good (n : ℕ) (r y ri ro : List Bool)
    (hn : (encodeTuple [encodeTuple [[],encodeTuple [r],ri,ro],true::y]).length ≤ n) :
    (finishM n).run (encodeTuple [encodeTuple [[],encodeTuple [r],ri,ro],true::y]) =
      PMF.pure (encodeTuple [encBit (decide (r=y))]) := by
  rw [finish_parse _ _ _ hn]
  congr 1
  let S := ld ([1,2] : List (Fin 42)) [encodeTuple [[],encodeTuple [r],ri,ro],true::y]
  have h1 : S 1 = encodeTuple [[],encodeTuple [r],ri,ro] := rfl
  have h2 : S 2 = true::y := rfl
  have h3 : S 3=[] := rfl
  have h4 : S 4=[] := rfl
  have h7 : S 7=[] := rfl
  have h39 : S 39=[] := rfl
  simp only [encodeTuple_cons,encodeTuple_nil,List.length_append,Prog.length_frame,List.length_nil,List.length_cons] at hn
  change run (finishCore _) S 41 = _
  rw [finishCore,run_ifBlank,if_neg (by simp [h2]),run_seq,run_prim,run_seq,
    run_frmN (o := 7) (a := 2) (by decide) _ _ (by simp [Prim.apply,Function.update_apply,h2]; omega),run_seq]
  rw [run_rdN (o := 3) (x := 1) (d := 39) (by decide) (by decide) (by decide) []
    (encodeTuple [encodeTuple [r],ri,ro]) _ _ (by simp [Prim.apply,Function.update_apply,h1,encodeTuple_cons])
    (by simp [Prim.apply,Function.update_apply,h39]) (by simp),run_seq]
  rw [run_rdN (o := 4) (x := 1) (d := 39) (by decide) (by decide) (by decide) (encodeTuple [r])
    (encodeTuple [ri,ro]) _ _ (by simp [Function.update_apply,encodeTuple_cons]) (by simp [Function.update_apply,Prim.apply,h39])
    (by simp [encodeTuple_single,Prog.length_frame]; omega),run_seq,run_prim,run_ifBit]
  by_cases he : r=y
  · subst y; simp [Prim.apply,Function.update_apply,h2,h4,h7,h3,encodeTuple_single,answer,run_putW]
  · have hh : encodeTuple [r] ≠ MultiTapeTM.frame y := fun e => he (by
      have := encodeTuple_injective (show encodeTuple [r]=encodeTuple [y] from by simpa [encodeTuple_single] using e)
      simpa using this)
    simp [Prim.apply,Function.update_apply,h2,h4,h7,h3,hh,he,answer,run_putW]
end Foundations.MerkleTree.MTV
