import Definitions.Def_Foundations_Impl_GenericThresholdDec_EncryptBatch

/-! # Pair each public key with its plaintext share and associated data -/
namespace Foundations.GenericThresholdDec.EncryptRows
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing MultiTapeTM ElGamalM GlueP GGMHM EtMR
open GenericThresholdSig (Word)

def regs : List (Fin 42) := [1,2,3,4,5]
def env (ks ws d pw acc : Word) := ld regs [ks,ws,d,pw,acc]
def row (B : ℕ) : Prog 42 := rdN 6 1 39 (B+1) ⨾ rdN 7 2 39 (B+1) ⨾ .prim (.copy 8 3) ⨾
  frmL 9 B [8,7] ⨾ .prim (.copy 10 4) ⨾ frmL 11 (4*B+2) [10,6,9] ⨾ frmN 5 11 (12*B+7) ⨾ keepP regs

def job (pw d k w : Word) := encodeTuple [pw,k,encodeTuple [d,w]]
theorem row_run (B : ℕ) (k w ks ws d pw acc : Word) (hk : k.length ≤ B) (hw : w.length ≤ B)
    (hd : d.length ≤ B) (hp : pw.length ≤ B) :
    run (row B) (env (frame k ++ ks) (frame w ++ ws) d pw acc) =
    env ks ws d pw (acc ++ frame (job pw d k w)) := by
  simp only [row,run_seq]
  rw [run_rdN (o:=6) (x:=1) (d:=39) (by decide) (by decide) (by decide) k ks _ _
    (by simp [env,regs,ld,updApp]) (by simp [env,regs,ld,updApp]) (by omega),
    run_rdN (o:=7) (x:=2) (d:=39) (by decide) (by decide) (by decide) w ws _ _
    (by simp [env,regs,ld,updApp]) (by simp [env,regs,ld,updApp]) (by omega)]
  simp only [run_prim,Prim.apply]
  rw [run_frmL_full 9 B [8,7] _ (by decide) (by decide) (by
    intro j hj; simp at hj; rcases hj with rfl|rfl <;> simp [env,regs,ld,updApp,hd,hw]),
    run_frmL_full 11 (4*B+2) [10,6,9] _ (by decide) (by decide) (by
    intro j hj; simp at hj; rcases hj with rfl|rfl|rfl <;> simp [env,regs,ld,updApp,clrL,GGM.length_encodeTuple'] <;> omega),
    run_frmN (by decide) _ _ (by simp [env,regs,ld,updApp,clrL,GGM.length_encodeTuple'];omega)]
  apply HashSignS.keep_eq
  · intro j hj; simp [regs] at hj; rcases hj with rfl|rfl|rfl|rfl|rfl <;> simp [env,regs,ld,updApp,clrL,job]
  · intro j hj; simp [regs] at hj; simp [env,regs,ld,updApp,Function.update_apply,hj]

def rows (B : ℕ) : ℕ → Prog 42
  | 0 => Prog.nop 1
  | n+1 => row B ⨾ rows B n

theorem rows_run (B : ℕ) (ks ws : List Word) (d pw acc : Word) (hn : ws.length = ks.length)
    (hk : ∀ k ∈ ks, k.length ≤ B) (hw : ∀ w ∈ ws, w.length ≤ B) (hd : d.length ≤ B) (hp : pw.length ≤ B) :
    run (rows B ks.length) (env (encodeTuple ks) (encodeTuple ws) d pw acc) =
      env [] [] d pw (acc ++ encodeTuple (List.zipWith (job pw d) ks ws)) := by
  induction ks generalizing ws acc with
  | nil => have e : ws = [] := List.length_eq_zero_iff.mp hn; simp [e,rows,run_nop,encodeTuple_nil]
  | cons k ks ih =>
    cases ws with
    | nil => simp at hn
    | cons w ws =>
      simp only [List.length_cons,List.zipWith_cons_cons,encodeTuple_cons,rows,run_seq]
      rw [row_run _ _ _ _ _ _ _ _ (hk _ (by simp)) (hw _ (by simp)) hd hp,ih ws _
        (by simpa using hn) (fun x hx => hk x (by simp [hx])) (fun x hx => hw x (by simp [hx]))]
      simp [List.append_assoc]

theorem shape (B n : ℕ) : (rows B n).LoopFree ∧ (rows B n).CoinFree := by
  have a := cf_rdN (6:Fin 42) 1 39 (B+1)
  have b := cf_rdN (7:Fin 42) 2 39 (B+1)
  have f := cf_frmL 9 B [8,7]
  have g := cf_frmL 11 (4*B+2) [10,6,9]
  have h := cf_frmN (5:Fin 42) 11 (12*B+7)
  have c := cf_keepP regs
  have rr : (row B).CoinFree := by simp only [Prog.CoinFree] at *; simp [row,Prog.coinFreeB, *]
  induction n with
  | zero => exact ⟨trivial,rfl⟩
  | succ n ih => exact ⟨⟨⟨lf_rdN ..,lf_rdN ..,trivial,lf_frmL ..,trivial,lf_frmL ..,lf_frmN ..,lf_keepP ..⟩,ih.1⟩,
      SchnorrM.SchnorrImpl.cf_seq rr ih.2⟩

theorem count_rows (B n : ℕ) : pcount (rows B n) ≤ n*(500*(B+1))+1 := by
  have h := pcount_keepP regs
  induction n with
  | zero => simp [rows,Prog.nop,pcount]
  | succ n ih =>
    simp only [rows,row,pcount,pcount_rdN,pcount_frmL,pcount_frmN,List.length_cons,List.length_nil]
    rw [Nat.succ_mul n]; omega

end Foundations.GenericThresholdDec.EncryptRows
