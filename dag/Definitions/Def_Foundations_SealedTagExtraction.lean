import Definitions.Def_Foundations_SealedTagFreshSecurity
import Definitions.Def_Foundations_CW_Adder

/-! Extract a message/tag forgery after selecting an encryption IV. The
ciphertext payload length is chosen at run time and may differ from the
selected message length. All pad bits come from the same full saved row. -/
namespace Foundations.SealedTagExtraction
open SigabaNeo Tape Tape.Prog GlueP ElGamalM GGMHM
abbrev W := List Bool

def plain (u pad : W) := OTP.xorWord u pad
def candidate (t : ℕ) (u pad : W) :=
  let x := plain u pad
  (x.take (x.length-t),x.drop (x.length-t))

def prepare (n t : ℕ) : Prog 42 :=
  .prim (.carry OTP.xorOp 1 2) ⨾ CWA.revN 3 1 n ⨾ CWA.revN 4 3 t ⨾ CWA.revN 5 3 n

def program (n t : ℕ) : Prog 42 := prepare n t ⨾ frmL 41 n [5,4]
noncomputable def machine (n t : ℕ) := parseM [1,2] (program n t) (n+1) (4*n+2)

theorem shape (n t : ℕ) : (program n t).LoopFree ∧ (program n t).CoinFree := by
  refine ⟨⟨⟨trivial,CWA.lf_revN ..,CWA.lf_revN ..,CWA.lf_revN ..⟩,lf_frmL ..⟩,?_⟩
  simp only [program,prepare,CoinFree,coinFreeB,Bool.and_eq_true_iff]
  exact ⟨⟨trivial,CWA.cf_revN ..,CWA.cf_revN ..,CWA.cf_revN ..⟩,cf_frmL ..⟩

theorem prepared (n t : ℕ) (u pad : W) (hu : u.length≤n) :
    let s := (prepare n t).run (ld ([1,2] : List (Fin 42)) [u,pad])
    s 5=(candidate t u pad).1 ∧ s 4=(candidate t u pad).2 := by
  dsimp only
  simp only [prepare,run_seq,run_prim,CWA.run_revN (show (3 : Fin 42)≠1 by decide),
    CWA.run_revN (show (4 : Fin 42)≠3 by decide),CWA.run_revN (show (5 : Fin 42)≠3 by decide)]
  simp [Prim.apply,ld,updApp,candidate,plain,OTP.xorWord,List.take_of_length_le,
    hu,List.take_reverse,List.drop_reverse,show u.length-t-n=0 by omega]

theorem law (n t : ℕ) (u pad : W) (hu : u.length≤n) (hp : pad.length≤n) :
    (machine n t).run (encodeTuple [u,pad]) =
      PMF.pure (encodeTuple [(candidate t u pad).1,(candidate t u pad).2]) := by
  rw [machine,run_parseM _ (by unfold Reserved;decide) _ (shape ..).1 (shape ..).2 _ _ _ rfl
    (by intro z hz; simp at hz;rcases hz with rfl|rfl <;> omega)
    (by simp [GGM.length_encodeTuple'];omega)]
  apply congrArg PMF.pure
  let s := (prepare n t).run (ld ([1,2] : List (Fin 42)) [u,pad])
  obtain ⟨hm,ht⟩ := prepared n t u pad hu
  change s 5=_ at hm
  change s 4=_ at ht
  change (frmL 41 n [5,4]).run s 41=_
  rw [run_frmL_full 41 n [5,4] s (by decide) (by decide) (by
    intro i hi
    simp at hi
    rcases hi with rfl|rfl
    · rw [hm]; simp [candidate,plain];omega
    · rw [ht]; simp [candidate,plain];omega)]
  have emp : s 41=[] := by
    simp [s,prepare,run_seq,run_prim,Prim.apply,CWA.run_revN (show (3 : Fin 42)≠1 by decide),
      CWA.run_revN (show (4 : Fin 42)≠3 by decide),CWA.run_revN (show (5 : Fin 42)≠3 by decide),ld,updApp]
  simp [clrL,hm,ht,emp]

theorem fresh (m tag u pad : W) (n : ℕ)
    (different : u ≠ OTP.xorWord (m++tag) pad) : candidate n u pad ≠ (m,tag) := by
  intro e
  have join := congrArg (fun z : W × W => z.1++z.2) e
  simp [candidate] at join
  apply different
  rw [← join]
  exact (OTP.xorWord_xorWord_right u pad).symm

theorem cost (n t : ℕ) : (machine n t).cost ≤ KM*(128*(n+t+1))^2 := by
  apply (cost_parseM_le _ (shape ..).1 _ _).trans
  apply Nat.mul_le_mul_left; apply Nat.pow_le_pow_left
  simp [program,prepare,pcount,CWA.pcount_revN,pcount_frmL];omega

end Foundations.SealedTagExtraction
