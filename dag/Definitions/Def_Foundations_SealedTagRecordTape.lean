import Definitions.Def_Foundations_SealedTagOneSignature
import Definitions.Def_Foundations_SealedTagFreshMachine

/-! Emit a real MAC trial ciphertext and its private history row from the
runtime message, actual signature (or dummy tag), IV and full pad. -/
namespace Foundations.SealedTagRecordTape
open SigabaNeo Tape Tape.Prog GlueP ElGamalM GGMHM SealedTagOneSignature

def privateWord (r : Row) :=
  match r.kept with
  | none => encodeTuple [r.iv,r.payload]
  | some ((m,t),pad) => encodeTuple [r.iv,r.payload,m,t,pad]

def prepare (B : ℕ) : Prog 42 :=
  .prim (.copy 5 1) ⨾ .prim (.copy 6 2) ⨾ CWA.revN 7 5 B ⨾ CWA.revN 6 7 B ⨾
  .prim (.carry OTP.xorOp 6 4) ⨾ .prim (.copy 8 6) ⨾ .prim (.copy 9 3)

def fields (keep : Bool) : List (Fin 42) := if keep then [3,6,1,2,4] else [3,6]
def program (B : ℕ) (keep : Bool) :=
  prepare B ⨾ frmL 10 B [9,8] ⨾ frmL 11 B (fields keep) ⨾ frmL 41 (10*B+5) [10,11]
noncomputable def machine (B : ℕ) (keep : Bool) := parseM [1,2,3,4] (program B keep) (B+1) (8*B+4)
theorem lf (B : ℕ) : (prepare B).LoopFree :=
  ⟨trivial,trivial,CWA.lf_revN ..,CWA.lf_revN ..,trivial,trivial,trivial⟩
theorem shape (B : ℕ) (keep : Bool) : (program B keep).LoopFree ∧ (program B keep).CoinFree := by
  refine ⟨⟨lf B,lf_frmL ..,lf_frmL ..,lf_frmL ..⟩,?_⟩
  have cp : (prepare B).CoinFree := by
    simpa [prepare,CoinFree,coinFreeB] using And.intro (CWA.cf_revN (7:Fin 42) 5 B) (CWA.cf_revN (6:Fin 42) 7 B)
  simp only [program,CoinFree,coinFreeB,Bool.and_eq_true_iff]
  exact ⟨cp,cf_frmL ..,cf_frmL ..,cf_frmL ..⟩

theorem law (B : ℕ) (keep : Bool) (m tag iv pad : W) (hm : m.length+tag.length≤B) (hi : iv.length≤B) (hp : pad.length≤B) :
    let r := record keep m tag iv pad
    (machine B keep).run (encodeTuple [m,tag,iv,pad])=PMF.pure (encodeTuple [wire r,privateWord r]) := by
  intro r
  rw [machine,run_parseM _ (by unfold Reserved;decide) _ (shape ..).1 (shape ..).2 _ _ _ rfl
    (by intro z hz; simp at hz;rcases hz with rfl|rfl|rfl|rfl <;> omega)
    (by simp [GGM.length_encodeTuple'];omega)]
  apply congrArg PMF.pure
  let u := OTP.xorWord (m++tag) pad
  let s := (prepare B).run (ld ([1,2,3,4] : List (Fin 42)) [m,tag,iv,pad])
  have h (i : Fin 42) : s i = (ld [1,2,3,4,6,8,9] [m,tag,iv,pad,u,u,iv]) i := by
    simp only [s,prepare,run_seq,run_prim,CWA.run_revN (by decide : (7:Fin 42)≠5),
      CWA.run_revN (by decide : (6:Fin 42)≠7)]
    have hm' : m.length≤B := by omega
    simp [Prim.apply,ld,updApp,u,OTP.xorWord,Function.update_apply,List.take_of_length_le hm',
      List.take_of_length_le (by simpa using hm' : m.reverse.length≤B),List.drop_eq_nil_iff.mpr hm',
      List.drop_eq_nil_iff.mpr (by simpa using hm' : m.reverse.length≤B)]
    split_ifs <;> simp_all
  have hu : u.length≤B := by simpa [u] using hm
  let pub := (frmL 10 B [9,8]).run s
  have pubLaw : pub = Function.update (clrL s [9,8]) 10 (encodeTuple [iv,u]) := by
    rw [show pub=(frmL 10 B [9,8]).run s from rfl,run_frmL_full _ _ _ _ (by decide) (by decide) (by
      intro a ha; simp at ha;rcases ha with rfl|rfl <;> simp [h,ld,updApp,hi,hu])]
    simp [h,ld,updApp]
  have len2 : ∀ i∈([3,6]:List (Fin 42)),(pub i).length≤B := by
    simp [pubLaw,clrL,h,ld,updApp,hi,hu]
  have len5 : ∀ i∈([3,6,1,2,4]:List (Fin 42)),(pub i).length≤B := by
    simp [pubLaw,clrL,h,ld,updApp,hi,hu,hp];omega
  change (frmL 41 (10*B+5) [10,11]).run ((frmL 11 B (fields keep)).run pub) 41=_
  cases keep <;> simp only [fields,ite_true,ite_false,Bool.false_eq_true] <;>
    rw [run_frmL_full 11 B _ _ (by decide) (by decide) (by first | exact len2 | exact len5)] <;>
    rw [run_frmL_full 41 (10*B+5) _ _ (by decide) (by decide) (by
      intro a ha;simp at ha;rcases ha with rfl|rfl <;> simp [pubLaw,clrL,h,ld,updApp,GGM.length_encodeTuple'] <;> omega)] <;>
    simp [r,record,wire,privateWord,u,pubLaw,clrL,h,ld,updApp]

theorem cost (B : ℕ) (keep : Bool) : (machine B keep).cost ≤ KM*(1024*(B+1))^2 := by
  apply (cost_parseM_le _ (shape ..).1 _ _).trans
  apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
  cases keep <;> simp [program,fields,prepare,pcount,CWA.pcount_revN,pcount_frmL] <;> omega
end Foundations.SealedTagRecordTape
