import Definitions.Def_Foundations_Impl_GenericThresholdSig_NormalizeKey

/-! # One packing step on canonical key-generator outputs -/
namespace Foundations.GenericThresholdSig.PackTape
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog ElGamalM GGMHM GlueP Turing

def store (x pk sk : Word) : Store 42 :=
  Function.update (Function.update (inputStore 0 x) 10 pk) 11 sk

def secret (indexed : Bool) (i : ℕ) (sk : Word) :=
  if indexed then GenericThresholdDec.serverKey i sk else sk

def appendSecret (indexed : Bool) (i B : ℕ) : Prog 42 :=
  if indexed then putW 6 (unary (i+1)) ⨾ frmL 7 B [6,5] ⨾ frmN 11 7 (4*B+2)
  else frmN 11 5 B

def step (indexed : Bool) (i B : ℕ) : Prog 42 :=
  rdN 1 0 39 (4*B+3) ⨾ rdL 1 39 (B+1) [4,5] ⨾ frmN 10 4 B ⨾ appendSecret indexed i B

theorem shape (indexed : Bool) (i B : ℕ) :
    (step indexed i B).LoopFree ∧ (step indexed i B).CoinFree := by
  have a := cf_rdN (1 : Fin 42) 0 39 (4*B+3)
  have b := cf_rdL (1 : Fin 42) 39 (B+1) [4,5]
  have c := cf_frmN (10 : Fin 42) 4 B
  have d := cf_frmN (11 : Fin 42) 5 B
  have e := cf_frmN (11 : Fin 42) 7 (4*B+2)
  have f := cf_frmL 7 B [6,5]
  have g := coinFree_putW (6 : Fin 42) (unary (i+1))
  constructor
  · refine ⟨lf_rdN ..,lf_rdL ..,lf_frmN ..,?_⟩
    cases indexed
    · exact lf_frmN ..
    · exact ⟨loopFree_putW ..,lf_frmL ..,lf_frmN ..⟩
  · simp only [Prog.CoinFree] at *
    cases indexed <;> simp [step,appendSecret,Prog.coinFreeB,a,b,c,d,e,f,g]

theorem count_step (indexed : Bool) (i B : ℕ) (hi : i+1 ≤ B) :
    pcount (step indexed i B) ≤ 120*(B+1) := by
  cases indexed <;> simp [step,appendSecret,pcount,pcount_rdN,pcount_rdL,pcount_frmN,pcount_putW,
    pcount_frmL,unary] <;> omega

theorem run_step (indexed : Bool) (i B : ℕ) (k : Key) (rest pk sk : Word)
    (h1 : k.1.length ≤ B) (h2 : k.2.length ≤ B) (hi : i+1 ≤ B) :
    run (step indexed i B) (store (MultiTapeTM.frame (NormalizeKey.wire k) ++ rest) pk sk) =
      store rest (pk ++ MultiTapeTM.frame k.1) (sk ++ MultiTapeTM.frame (secret indexed i k.2)) := by
  let s := store (MultiTapeTM.frame (NormalizeKey.wire k) ++ rest) pk sk
  let a := Function.update (Function.update s 1 (NormalizeKey.wire k)) 0 rest
  let b := Function.update (updApp a [4,5] [k.1,k.2]) 1 []
  let c := Function.update (Function.update b 10 (pk ++ MultiTapeTM.frame k.1)) 4 []
  have e1 : run (rdN 1 0 39 (4*B+3)) s = a := by
    rw [run_rdN (by decide) (by decide) (by decide) (NormalizeKey.wire k) rest _ s
      (by simp [s,store,inputStore]) (by simp [s,store,inputStore])
      (by simp [NormalizeKey.wire,GGM.length_encodeTuple']; omega)]
    simp [a,s,store,inputStore]
  have e2 : run (rdL 1 39 (B+1) [4,5]) a = b := by
    apply run_rdL (by decide) (B+1) [4,5] [k.1,k.2] [] a rfl (by decide) (by decide)
    · intro z hz; simp at hz; rcases hz with rfl | rfl <;> omega
    · simp [a,NormalizeKey.wire]
    · simp [a,s,store,inputStore]
  have e3 : run (frmN 10 4 B) b = c := by
    rw [run_frmN (by decide) _ _ (by simpa [b,a,s,updApp,store,inputStore] using h1)]
    simp [c,b,a,s,updApp,store,inputStore]
  change run (step indexed i B) s = _
  rw [step,run_seq,e1,run_seq,e2,run_seq,e3]
  cases indexed with
  | false =>
    rw [appendSecret,if_neg (by decide),run_frmN (by decide) _ _ (by
      simpa [c,b,a,s,updApp,store,inputStore] using h2)]
    funext j
    by_cases j=0 <;> by_cases j=1 <;> by_cases j=4 <;> by_cases j=5 <;>
      simp_all [secret,c,b,a,s,updApp,store,inputStore,Function.update_apply]
  | true =>
    rw [appendSecret,if_pos rfl,run_seq,run_putW,run_seq,run_frmL_full 7 B [6,5] _ (by decide) (by decide) (by
      intro z hz; simp at hz; rcases hz with rfl | rfl <;> simp [c,b,a,s,updApp,store,inputStore,unary,hi,h2])]
    rw [run_frmN (by decide) _ _ (by
      simp [c,b,a,s,updApp,store,inputStore,clrL,GGM.length_encodeTuple',unary]; omega)]
    funext j
    by_cases j=0 <;> by_cases j=1 <;> by_cases j=4 <;> by_cases j=5 <;> by_cases j=6 <;> by_cases j=7 <;>
      simp_all [secret,GenericThresholdDec.serverKey,c,b,a,s,updApp,store,inputStore,clrL,Function.update_apply]

end Foundations.GenericThresholdSig.PackTape
