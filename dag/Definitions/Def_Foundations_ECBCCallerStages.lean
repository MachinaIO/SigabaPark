import Definitions.Def_Foundations_CMACCallerStages
import Definitions.Def_Foundations_ANSIRawMachine

/-! # Split one serialized ECBC key into independent halves and route the two jobs -/
namespace Foundations.ECBCCallerStages
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP ElGamalM GGMHM
abbrev W := List Bool

def splitP (h B : ℕ) : Prog 42 := mvL 4 2 h ⨾ frmL 41 B [3,4,2]
def inner (b : W) (B : ℕ) : Prog 42 := putW 4 b ⨾ frmL 5 B [4,2,1] ⨾ frmL 41 (8*B+8) [5,3]
def outer (b : W) (B : ℕ) : Prog 42 := putW 3 b ⨾ frmL 41 B [3,2,1]

theorem flags_split (h B : ℕ) : (splitP h B).LoopFree ∧ (splitP h B).CoinFree :=
  ⟨⟨lf_mvL ..,lf_frmL ..⟩,SchnorrM.SchnorrImpl.cf_seq (cf_mvL ..) (cf_frmL ..)⟩
theorem flags_inner (b : W) (B : ℕ) : (inner b B).LoopFree ∧ (inner b B).CoinFree :=
  ⟨⟨loopFree_putW ..,lf_frmL ..,lf_frmL ..⟩,SchnorrM.SchnorrImpl.cf_seq (coinFree_putW ..)
    (SchnorrM.SchnorrImpl.cf_seq (cf_frmL ..) (cf_frmL ..))⟩
theorem flags_outer (b : W) (B : ℕ) : (outer b B).LoopFree ∧ (outer b B).CoinFree :=
  ⟨⟨loopFree_putW ..,lf_frmL ..⟩,SchnorrM.SchnorrImpl.cf_seq (coinFree_putW ..) (cf_frmL ..)⟩

theorem split_run (h B : ℕ) (a k m : W) (hk : k.length ≤ B) (hm : m.length ≤ B) :
    (splitP h B).run (ld [1,2,3] [a,k,m]) 41=encodeTuple [m,k.take h,k.drop h] := by
  simp only [splitP,run_seq,run_mvL (by decide : (4:Fin 42)≠2)]
  rw [run_frmL 41 B [3,4,2] _ (by decide) (by decide) (by
    intro i hi;simp at hi;rcases hi with rfl|rfl|rfl <;> simp [ld,updApp] <;> omega)]
  simp [ld,updApp]

theorem inner_run (B : ℕ) (b m k j : W) (h1 : b.length ≤ B) (h2 : m.length ≤ B)
    (h3 : k.length ≤ B) (h4 : j.length ≤ B) :
    (inner b B).run (ld [1,2,3] [m,k,j]) 41=encodeTuple [encodeTuple [b,k,m],j] := by
  simp only [inner,run_seq,run_putW]
  rw [run_frmL_full 5 B [4,2,1] _ (by decide) (by decide) (by
    intro i hi;simp at hi;rcases hi with rfl|rfl|rfl <;> simp [ld,updApp] <;> omega)]
  rw [run_frmL 41 (8*B+8) [5,3] _ (by decide) (by decide) (by
    intro i hi;simp at hi;rcases hi with rfl|rfl <;> simp [ld,updApp,clrL,GGM.length_encodeTuple'] <;> omega)]
  simp [ld,updApp,clrL]

theorem outer_run (B : ℕ) (b m j : W) (h1 : b.length ≤ B) (h2 : m.length ≤ B) (h3 : j.length ≤ B) :
    (outer b B).run (ld [1,2] [m,j]) 41=encodeTuple [b,j,m] := by
  simp only [outer,run_seq,run_putW]
  rw [run_frmL 41 B [3,2,1] _ (by decide) (by decide) (by
    intro i hi;simp at hi;rcases hi with rfl|rfl|rfl <;> simp [ld,updApp] <;> omega)]
  simp [ld,updApp]

end Foundations.ECBCCallerStages
