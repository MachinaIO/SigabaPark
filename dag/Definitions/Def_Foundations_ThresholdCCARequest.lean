import Definitions.Def_Foundations_ThresholdDecReplace
import Definitions.Def_Foundations_Impl_GenericThresholdSig_Select

/-! # Forming the ordinary CCA challenge from the sharing used in the local batch -/
namespace Foundations.ThresholdCCARequest
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MultiTapeTM ElGamalM GGMHM GlueP
open GenericThresholdSig (Word)
open GenericThresholdSig.SelectTape (select state select_run)
open GenericThresholdDecC.Hybrid (fill)

def pack (B k : ℕ) : Prog 42 := .prim (.copy 3 1) ⨾ putW 4 (fill k) ⨾
  frmL 5 B [1,23] ⨾ frmL 6 B [3,4] ⨾ frmL 41 (4*B+2) [5,6]

def code (B k n j : ℕ) : Prog 42 := putW 21 (unary j) ⨾ select B n ⨾ pack B k

noncomputable def machine (B k n j : ℕ) := parseM [1,20] (code B k n j) (B+1) (4*B+2)

theorem shape (B k n j : ℕ) : (code B k n j).LoopFree ∧ (code B k n j).CoinFree := by
  obtain ⟨lf,cf⟩ := GenericThresholdSig.SelectTape.skip_shape B n
  have a := cf_rdN (23:Fin 42) 20 39 (B+1)
  have b := coinFree_putW (21:Fin 42) (unary j)
  have c := coinFree_putW (4:Fin 42) (fill k)
  have e := cf_frmL (5:Fin 42) B [1,23]
  have f := cf_frmL (6:Fin 42) B [3,4]
  have g := cf_frmL (41:Fin 42) (4*B+2) [5,6]
  constructor
  · simp [code,pack,select,LoopFree,loopFree_putW,lf,lf_rdN,lf_frmL]
  · simp only [CoinFree] at *
    simp [code,pack,select,coinFreeB, *]

theorem pack_run (B k : ℕ) (s : Store 42) (clear : ∀ i ∈ ([4,5,6,41] : List (Fin 42)),s i=[])
    (hd : (s 1).length≤B) (hx : (s 23).length≤B) (hk : k≤B) :
    (pack B k).run s 41 = encodeTuple [encodeTuple [s 1,s 23],encodeTuple [s 1,fill k]] := by
  have h4 := clear 4 (by decide)
  have h5 := clear 5 (by decide)
  have h6 := clear 6 (by decide)
  have h41 := clear 41 (by decide)
  simp only [pack,run_seq,run_prim,Prim.apply,run_putW]
  rw [run_frmL_full 5 B [1,23] _ (by decide) (by decide) (by
    intro i hi;simp at hi;rcases hi with rfl|rfl <;> simp [hd,hx]),
    run_frmL_full 6 B [3,4] _ (by decide) (by decide) (by
    intro i hi;simp at hi;rcases hi with rfl|rfl <;> simp [clrL,h4,fill,hd,hk]),
    run_frmL 41 (4*B+2) [5,6] _ (by decide) (by decide) (by
    intro i hi;simp at hi;rcases hi with rfl|rfl <;> simp [clrL,h4,h5,h6,fill,GGM.length_encodeTuple'] <;> omega)]
  simp [clrL,h4,h5,h6,h41]

theorem request (B k n : ℕ) (j : Fin n) (xs : List Word) (d : Word) (hn : xs.length=n)
    (hw : (encodeTuple xs).length≤B) (hd : d.length≤B) (hk : k≤B) (width : ∀ w ∈ xs,w.length=k) :
    (machine B k n j).run (encodeTuple [d,encodeTuple xs]) = PMF.pure
      (encodeTuple [encodeTuple [d,Threshold.share n (encodeTuple xs) (j+1)],encodeTuple [d,fill k]]) := by
  let s : Store 42 := ld [1] [d]
  let i : Fin xs.length := ⟨j.val,by rw [hn];exact j.isLt⟩
  have initial : Function.update (ld ([1,20] : List (Fin 42)) [d,encodeTuple xs]) 21 (unary j)=state s xs i := by
    funext a;by_cases a=1 <;> by_cases a=20 <;> by_cases a=21 <;> simp_all [s,state,ld,updApp,Function.update_apply,i]
  have share : Threshold.share n (encodeTuple xs) (j+1)=xs[i] := by
    unfold Threshold.share
    rw [show decodeTuple n (encodeTuple xs)=xs from hn ▸ decodeTuple_encodeTuple xs]
    simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem i.isLt,i]
  rw [machine,run_parseM _ (by unfold Reserved;decide) _ (shape ..).1 (shape ..).2 _ _ _ rfl
    (by intro w h;simp at h;rcases h with rfl|rfl <;> omega)
    (by simp only [encodeTuple_cons,encodeTuple_nil,List.length_append,List.length_nil,MultiTapeTM.length_frame];omega)]
  simp only [code,run_seq,run_putW]
  rw [initial,select_run B n s xs i hn.le (by simp [s,ld,updApp]) (by simp [s,ld,updApp])
    (by simp [s,ld,updApp]) (fun w h => (width w h).le.trans hk),pack_run,share]
  · simp [state,s,ld,updApp]
  · intro a ha;simp at ha;rcases ha with rfl|rfl|rfl|rfl <;> simp [s,state,ld,updApp]
  · simpa [s,state,ld,updApp] using hd
  · simpa using (width xs[i] (List.getElem_mem ..)).le.trans hk
  · exact hk

theorem cost (B k n j : ℕ) : (machine B k n j).cost ≤ KM*(200*(B+1)+n*(8*(B+1)+6)+2*(k+j)+30)^2 := by
  apply (cost_parseM_le [1,20] (shape ..).1 _ _).trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  simp [code,pack,select,pcount,pcount_putW,GenericThresholdSig.SelectTape.skip_count,pcount_frmL,pcount_rdN,fill,unary];omega

end Foundations.ThresholdCCARequest
