import Definitions.Def_Foundations_GlueP
import Definitions.Def_Foundations_CTR_Impl

/-! # Output machines for the counter-mode pad loop
Read the framed IV and message, concatenate the returned pad blocks, and XOR the
message with that pad. Encryption returns a framed ciphertext pair. Decryption
returns a framed plaintext. -/
namespace Foundations.CTRPad
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing GGMHM GlueP ElGamalM

def flattenP (B n : ℕ) : Prog 42 := rep 5 (rdN 5 2 39 B) n

theorem flatten_run (B : ℕ) (ys : List (List Bool)) (s : Store 42)
    (hs : s 2 = encodeTuple ys) (hd : s 39 = []) (hy : ∀ y ∈ ys, y.length < B) :
    run (flattenP B ys.length) s = Function.update (Function.update s 5 (s 5 ++ ys.flatten)) 2 [] := by
  induction ys generalizing s with
  | nil => simp [flattenP,rep,Function.update_eq_self,encodeTuple_nil] at hs ⊢; exact hs
  | cons y ys ih =>
    change run (rdN 5 2 39 B ⨾ flattenP B ys.length) s = _
    rw [run_seq,run_rdN (by decide) (by decide) (by decide) y (encodeTuple ys) B _ (hs.trans (encodeTuple_cons ..)) hd (hy _ (by simp))]
    rw [ih _ (by simp) (by simp [Function.update_apply,hd]) (fun z hz => hy _ (by simp [hz]))]
    funext i
    by_cases h : i = 2 <;> by_cases g : i = 5 <;> simp [Function.update_apply,h,g,List.append_assoc]

def outP (enc : Bool) (B n : ℕ) : Prog 42 :=
  rdL 1 39 B [3,4] ⨾ flattenP B n ⨾ .prim (.carry OTP.xorOp 4 5) ⨾
    if enc then frmL 6 B [3,4] ⨾ frmL 41 B [6] else frmL 41 B [4]

theorem out_shape (enc : Bool) (B n : ℕ) : (outP enc B n).LoopFree ∧ (outP enc B n).CoinFree := by
  have a := cf_rdL (1 : Fin 42) 39 B [3,4]
  have h := cf_rep (5 : Fin 42) (cf_rdN (5 : Fin 42) 2 39 B) n
  have c := cf_frmL 6 B [3,4]; have d := cf_frmL 41 B [6]; have e := cf_frmL 41 B [4]
  constructor
  · cases enc <;> exact ⟨lf_rdL ..,lf_rep _ (lf_rdN ..) _,trivial,by first | exact lf_frmL .. | exact ⟨lf_frmL ..,lf_frmL ..⟩⟩
  · simp only [Prog.CoinFree] at *
    cases enc <;> simp [outP,flattenP,Prog.coinFreeB, *]

def output (enc : Bool) (x msg pad : List Bool) := if enc then
    encodeTuple [encodeTuple [x,OTP.xorWord msg pad]] else encodeTuple [OTP.xorWord msg pad]

noncomputable def outM (enc : Bool) (B n : ℕ) := parseM [1,2] (outP enc (B+1) n) (B+1) B

theorem out_run (enc : Bool) (B : ℕ) (x msg : List Bool) (ys : List (List Bool))
    (hn : (encodeTuple [encodeTuple [x,msg],encodeTuple ys]).length ≤ B)
    (hy : ∀ y ∈ ys, y.length ≤ B) :
    (outM enc B ys.length).run (encodeTuple [encodeTuple [x,msg],encodeTuple ys]) =
      PMF.pure (output enc x msg ys.flatten) := by
  have hb := hn
  simp only [PRFMAC.length_two] at hb
  rw [outM, run_parseM _ (by unfold Reserved; decide) _ (out_shape ..).1 (out_shape ..).2 _ _ _ rfl (by
    intro z hz; simp at hz; rcases hz with rfl|rfl
    · rw [PRFMAC.length_two]; omega
    · omega) hn]
  congr 1
  simp only [outP,run_seq]
  rw [run_rdL (by decide) _ [3,4] [x,msg] [] _ rfl (by decide) (by decide)
    (by intro z hz; simp at hz; rcases hz with rfl|rfl <;> omega)
    (by simp [ld,updApp,Function.update_apply]) (by simp [ld,updApp,Function.update_apply])]
  rw [flatten_run _ ys _ (by simp [ld,updApp,Function.update_apply])
    (by simp [ld,updApp,Function.update_apply]) (fun y h => Nat.lt_succ_of_le (hy _ h))]
  simp only [run_prim,Prim.apply]
  cases enc
  · simp only [Bool.false_eq_true,if_false]
    rw [run_frmL 41 _ [4] _ (by decide) (by decide) (by
      intro i hi; simp at hi; subst i; simp [ld,updApp,Function.update_apply,length_carryOp] <;> omega)]
    simp [output,ld,updApp,Function.update_apply,OTP.xorWord]
  · simp only [if_true,run_seq]
    rw [run_frmL_full 6 _ [3,4] _ (by decide) (by decide) (by
      intro i hi; simp at hi; rcases hi with rfl|rfl <;> simp [ld,updApp,Function.update_apply,length_carryOp] <;> omega)]
    rw [run_frmL 41 _ [6] _ (by decide) (by decide) (by
      intro i hi; simp at hi; subst i
      simp [ld,updApp,clrL,Function.update_apply,PRFMAC.length_two,length_carryOp] <;> omega)]
    simp [output,ld,updApp,clrL,Function.update_apply,OTP.xorWord]

theorem out_cost (enc : Bool) (B n : ℕ) :
    (outM enc B n).cost ≤ KM*(B+(n+12)*(8*(B+1)+4)+20)^2 := by
  apply (cost_parseM_le _ (out_shape enc _ n).1 _ _).trans
  apply Nat.mul_le_mul_left; apply Nat.pow_le_pow_left
  cases enc <;> simp [outP,flattenP,pcount,pcount_rdL,pcount_rdN,pcount_rep,pcount_frmL] <;> nlinarith

end Foundations.CTRPad
