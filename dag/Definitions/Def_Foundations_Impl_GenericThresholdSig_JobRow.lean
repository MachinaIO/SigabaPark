import Definitions.Def_Foundations_Impl_GenericThresholdSig_BlameCost
import Definitions.Def_Foundations_Impl_GenericThresholdSig_Select

/-! # Build the labeled verification input for one threshold share -/
namespace Foundations.GenericThresholdSig.JobTape
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing ElGamalM GGMHM GlueP EtMR
open SelectTape (select select_run)

def regs : List (Fin 42) := [4,5,6,7,8,9]
def env (pk m js ws acc pw : Word) : Store 42 := ld regs [pk,m,js,ws,acc,pw]

def takePair (B : ℕ) : Prog 42 :=
  rdN 21 6 39 (B+1) ⨾ rdN 25 7 39 (B+1) ⨾ .prim (.copy 24 21) ⨾ .prim (.tail 21) ⨾ .prim (.copy 20 4)

def frameJob (B : ℕ) : Prog 42 :=
  .prim (.copy 28 9) ⨾ .prim (.copy 29 5) ⨾ frmL 26 B [28,23,29,25] ⨾
    frmL 27 (8*B+4) [26,24] ⨾ frmN 8 27 (20*B+10) ⨾ keepP regs

def row (B n : ℕ) := takePair B ⨾ select B n ⨾ frameJob B

theorem row_shape (B n : ℕ) : (row B n).LoopFree ∧ (row B n).CoinFree := by
  have r := SelectTape.skip_shape B n
  have a := cf_rdN (21:Fin 42) 6 39 (B+1)
  have b := cf_rdN (25:Fin 42) 7 39 (B+1)
  have c := cf_rdN (23:Fin 42) 20 39 (B+1)
  have d := cf_frmL 26 B [28,23,29,25]
  have e := cf_frmL 27 (8*B+4) [26,24]
  have f := cf_frmN (8:Fin 42) 27 (20*B+10)
  have g := cf_keepP regs
  constructor
  · exact ⟨⟨lf_rdN ..,lf_rdN ..,trivial,trivial,trivial⟩,⟨r.1,lf_rdN ..⟩,trivial,trivial,lf_frmL ..,lf_frmL ..,lf_frmN ..,lf_keepP ..⟩
  · have rr := r.2
    simp only [Prog.CoinFree] at *
    simp [row,takePair,SelectTape.select,frameJob,Prog.coinFreeB, *]

theorem row_count (B n : ℕ) : pcount (row B n) ≤ 1000*(n+1)*(B+1) := by
  have h := pcount_keepP regs
  simp [row,takePair,frameJob,SelectTape.select,pcount,pcount_rdN,pcount_frmN,pcount_frmL,
    SelectTape.skip_count]
  nlinarith

theorem row_run (b : Signature.Params) (B n : ℕ) (keys : List Word) (j : Fin keys.length)
    (m w js ws acc : Word) (hn : keys.length = n) (hB : n ≤ B)
    (hk : ∀ k ∈ keys, k.length ≤ B) (hm : m.length ≤ B) (hw : w.length ≤ B)
    (hp : (Signature.paramsWord b).length ≤ B) :
    run (row B n) (env (encodeTuple keys) m (MultiTapeTM.frame (unary (j+1)) ++ js)
      (MultiTapeTM.frame w ++ ws) acc (Signature.paramsWord b)) =
      env (encodeTuple keys) m js ws
        (acc ++ MultiTapeTM.frame (BlameTape.job b keys[j] m w (BlameTape.tag (j+1)))) (Signature.paramsWord b) := by
  let pw := Signature.paramsWord b
  let s := env (encodeTuple keys) m (MultiTapeTM.frame (unary (j+1)) ++ js) (MultiTapeTM.frame w ++ ws) acc pw
  let a := Function.update (Function.update (Function.update (Function.update s 6 js) 7 ws) 24 (unary (j+1))) 25 w
  let c := Function.update (Function.update (SelectTape.state a (keys.drop j) 0) 23 keys[j]) 20 (encodeTuple (keys.drop (j+1)))
  have hj : j.val+1 ≤ B := by omega
  have e1 : run (takePair B) s = SelectTape.state a keys j := by
    simp only [takePair,run_seq]
    rw [run_rdN (o:=21) (x:=6) (d:=39) (by decide) (by decide) (by decide) (unary (j+1)) js _ _
        (by simp [s,env,regs,ld,updApp]) (by simp [s,env,regs,ld,updApp]) (by simp [unary]; omega)]
    rw [run_rdN (o:=25) (x:=7) (d:=39) (by decide) (by decide) (by decide) w ws _ _
        (by simp [s,env,regs,ld,updApp]) (by simp [s,env,regs,ld,updApp]) (by omega)]
    funext t
    by_cases t=6 <;> by_cases t=7 <;> by_cases t=20 <;> by_cases t=21 <;> by_cases t=24 <;> by_cases t=25 <;>
      simp_all [run_prim,Prim.apply,SelectTape.state,a,s,env,regs,ld,updApp,Function.update_apply,unary,List.replicate_succ]
  have e2 : run (select B n) (SelectTape.state a keys j) = c :=
    select_run _ _ _ _ _ hn.le (by simp [a,s,env,regs,ld,updApp]) (by simp [a,s,env,regs,ld,updApp]) (by simp [a,s,env,regs,ld,updApp]) hk
  change run (row B n) s = _
  rw [row,run_seq,e1,run_seq,e2]
  simp only [frameJob,run_seq,run_prim,Prim.apply]
  have hjk := hk keys[j.val] (List.getElem_mem ..)
  rw [run_frmL_full 26 B [28,23,29,25] _ (by decide) (by decide) (by
    intro t ht; simp at ht; rcases ht with rfl | rfl | rfl | rfl <;> simp [c,SelectTape.state,a,s,env,regs,ld,updApp,hjk,hm,hw,pw,hp])]
  rw [run_frmL_full 27 (8*B+4) [26,24] _ (by decide) (by decide) (by
    intro t ht; simp at ht; rcases ht with rfl | rfl <;>
      simp [c,SelectTape.state,a,s,env,regs,ld,updApp,clrL,unary,GGM.length_encodeTuple',pw] <;> omega)]
  rw [run_frmN (by decide) _ _ (by
    simp [c,SelectTape.state,a,s,env,regs,ld,updApp,clrL,unary,GGM.length_encodeTuple',pw]; omega)]
  apply HashSignS.keep_eq
  · intro t ht; simp [regs] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [c,SelectTape.state,a,s,env,regs,ld,updApp,clrL,BlameTape.job,BlameTape.tag,encodeTuple_cons,encodeTuple_nil,pw]
  · intro t ht
    simp [regs] at ht
    simp [env,regs,ld,updApp,Function.update_apply,ht]

end Foundations.GenericThresholdSig.JobTape
