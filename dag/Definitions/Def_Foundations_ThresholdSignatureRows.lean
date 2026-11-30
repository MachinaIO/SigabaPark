import Definitions.Def_Foundations_ThresholdPublicKeyPort
import Definitions.Def_Foundations_ThresholdSignatureSubmission

/-! # Compiled extraction of the first matching threshold signature component -/
namespace Foundations.ThresholdSignatureRows
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing MultiTapeTM ElGamalM GlueP EtMR
open GenericThresholdSig (Word)

def env (s : Store 42) (is vs : Word) (found : Option Word) : Store 42 :=
  Function.update (Function.update (Function.update (Function.update s 4 is) 5 vs) 8
    (if found.isSome then [true] else [])) 9 (found.getD [])

def chooseP : Prog 42 := .ifBlank 8 (.ifBit 10 (.prim (.copy 9 13) ⨾ .prim (.snoc 8 true)) (Prog.nop 9)) (Prog.nop 9)
def row (N n B : ℕ) : Prog 42 :=
  rdN 6 4 39 (N+1) ⨾ mvL 7 6 n ⨾ .prim (.carry EtMR.zeroOp 7 7) ⨾ .prim (.eq 7 12 10) ⨾
    rdN 11 5 39 (N+1) ⨾ mvL 13 11 B ⨾ chooseP ⨾ clrs [6,7,10,11,13]

def code (N n B : ℕ) : ℕ → Prog 42
  | 0 => Prog.nop 4
  | t+1 => row N n B ⨾ code N n B t

def pick (j : ℕ) (pairs : List (ℕ × Word)) := (pairs.find? (fun z => z.1==j)).map Prod.snd
def pairs (n B t : ℕ) (is vs : Word) :=
  ((GenericThresholdSig.ShareTape.parts n t is).map List.length).zip (GenericThresholdSig.ShareTape.parts B t vs)

theorem choose_run (s : Store 42) (is vs a : Word) (found : Option Word) (hit : Bool) :
    run chooseP (Function.update (Function.update (env s is vs found) 10 [hit]) 13 a) =
      Function.update (Function.update (env s is vs (found.or (if hit then some a else none))) 10 [hit]) 13 a := by
  cases found <;> cases hit <;> funext i <;> by_cases i=8 <;> by_cases i=9 <;>
    simp_all [chooseP,env,run_ifBlank,run_ifBit,run_prim,run_seq,run_nop,Prim.apply,hd,Function.update_apply]

set_option maxHeartbeats 1200000 in
theorem row_run (N n B j : ℕ) (s : Store 42) (clean : ∀ i ∈ ([6,7,10,11,13,39] : List (Fin 42)),s i=[])
    (target : s 12=List.replicate j false) (is vs : Word) (found : Option Word)
    (hi : is.length≤N) (hv : vs.length≤N) :
    run (row N n B) (env s is vs found) =
      env s (dropFrame is) (dropFrame vs) (found.or (if ((unframe is).take n).length=j then some ((unframe vs).take B) else none)) := by
  have a := clean 6 (by decide);have b := clean 7 (by decide);have c := clean 10 (by decide)
  have d := clean 11 (by decide);have e := clean 13 (by decide);have f := clean 39 (by decide)
  simp only [row,run_seq]
  rw [HashSignS.run_rdN_gen (o:=6) (x:=4) (d:=39) (by decide) (by decide) (by decide) _ _ (by simp [env,f]) (by simp [env];omega),
      run_mvL (i:=7) (j:=6) (by decide)]
  simp only [run_prim,Prim.apply,EtMR.carryOp_zeroOp]
  rw [HashSignS.run_rdN_gen (o:=11) (x:=5) (d:=39) (by decide) (by decide) (by decide) _ _
        (by simp [env,f]) (by simp [env];omega),run_mvL (i:=13) (j:=11) (by decide)]
  funext i
  rw [run_clrs]
  by_cases hi' : i ∈ ([6,7,10,11,13] : List (Fin 42))
  · have hsi := clean i (by simpa using List.mem_append_left [39] hi')
    simp only [hi',if_true]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi'
    rcases hi' with h|h|h|h|h <;> subst i <;> simpa [env] using hsi.symm
  · simp only [hi',if_false]
    cases found <;> by_cases hit : min n (unframe is).length=j <;>
      simp [chooseP,env,run_ifBlank,run_ifBit,run_seq,run_prim,run_nop,Prim.apply,hd,EtMR.carryOp_zeroOp,
        target, hit, a,b,c,d,e,f] at *
    all_goals simp_all [Function.update_apply]
    all_goals split_ifs <;> simp_all

theorem code_run (N n B j t : ℕ) (s : Store 42) (clean : ∀ i ∈ ([6,7,10,11,13,39] : List (Fin 42)),s i=[])
    (target : s 12=List.replicate j false) (is vs : Word) (found : Option Word)
    (hi : is.length≤N) (hv : vs.length≤N) :
    run (code N n B t) (env s is vs found) =
      env s (GenericThresholdSig.ShareTape.rest t is) (GenericThresholdSig.ShareTape.rest t vs)
        (found.or (pick j (pairs n B t is vs))) := by
  induction t generalizing is vs found with
  | zero => simp [code,run_nop,pick,pairs,GenericThresholdSig.ShareTape.parts,GenericThresholdSig.ShareTape.rest]
  | succ t ih =>
    rw [code,run_seq,row_run _ _ _ j s clean target _ _ found hi hv,
      ih _ _ _ ((HashSignS.length_dropFrame_le _).trans hi) ((HashSignS.length_dropFrame_le _).trans hv)]
    cases found <;> by_cases h : min n (unframe is).length=j <;>
      simp [GenericThresholdSig.ShareTape.rest,pairs,pick,GenericThresholdSig.ShareTape.parts,h]

theorem shape (N n B t : ℕ) : (code N n B t).LoopFree ∧ (code N n B t).CoinFree := by
  have d := cf_rdN (6:Fin 42) 4 39 (N+1)
  have m := cf_mvL (7:Fin 42) 6 n
  have a := cf_rdN (11:Fin 42) 5 39 (N+1)
  have b := cf_mvL (13:Fin 42) 11 B
  have c := cf_clrs [6,7,10,11,13]
  induction t with
  | zero => exact ⟨trivial,rfl⟩
  | succ t ih =>
    constructor
    · simp [code,row,chooseP,LoopFree,Prog.nop,lf_rdN,lf_mvL,lf_clrs,ih.1]
    · have h := ih.2
      simp only [CoinFree] at *
      simp [code,row,chooseP,coinFreeB,Prog.nop, *]

theorem count (N n B t : ℕ) : (code N n B t).pcount ≤ t*(20*N+4*n+4*B+60)+1 := by
  induction t with
  | zero => simp [code,Prog.nop,pcount]
  | succ t ih =>
    simp [code,row,chooseP,Prog.nop,pcount,pcount_mvL,pcount_rdN,pcount_clrs,Nat.add_mul]
    omega

end Foundations.ThresholdSignatureRows
