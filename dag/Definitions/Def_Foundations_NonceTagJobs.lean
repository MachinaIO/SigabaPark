import Definitions.Def_Foundations_NonceTagVerifier
import Definitions.Def_Foundations_CW_Machines

/-! # Prepare the hash and nonce-pad jobs from a single nonce-signing request -/
namespace Foundations.NonceTagJobs
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open GlueP ElGamalM GGMHM
open HashAuthTape (Word)

def prepare (a b : Word) (h N : ℕ) : Prog 42 :=
  rdL 0 39 (N+1) [1,2,3,4] ⨾ mvL 5 2 h ⨾ putW 6 a ⨾ putW 7 b ⨾
    frmL 8 N [6,5,3] ⨾ frmL 9 N [7,2,4] ⨾ frmL 41 (8*N+8) [8,9,10]

theorem flags (a b : Word) (h N : ℕ) : (prepare a b h N).LoopFree ∧ (prepare a b h N).CoinFree := by
  refine ⟨⟨lf_rdL ..,lf_mvL ..,loopFree_putW ..,loopFree_putW ..,lf_frmL ..,lf_frmL ..,lf_frmL ..⟩,?_⟩
  exact SchnorrM.SchnorrImpl.cf_seq (cf_rdL ..) (SchnorrM.SchnorrImpl.cf_seq (cf_mvL ..) (SchnorrM.SchnorrImpl.cf_seq (coinFree_putW ..) (SchnorrM.SchnorrImpl.cf_seq (coinFree_putW ..) (SchnorrM.SchnorrImpl.cf_seq (cf_frmL ..) (SchnorrM.SchnorrImpl.cf_seq (cf_frmL ..) (cf_frmL ..))))))

theorem output (a b pw k m v : Word) (h N : ℕ) (ha : a.length ≤ N) (hb : b.length ≤ N)
    (hz : (encodeTuple [pw,k,m,v]).length ≤ N) :
    (prepare a b h N).run (inputStore 0 (encodeTuple [pw,k,m,v])) 41 =
      encodeTuple [encodeTuple [a,k.take h,m],encodeTuple [b,k.drop h,v],[]] := by
  have H := hz
  simp [GGM.length_encodeTuple'] at H
  simp only [prepare,run_seq]
  rw [run_rdL_input [1,2,3,4] (by unfold Reserved; decide) (N+1) [pw,k,m,v] rfl
    (by intro z hz; simp at hz; rcases hz with rfl|rfl|rfl|rfl <;> omega)
    _ (by simp [inputStore]) (by simp [inputStore])
    (by intro i hi; simp at hi; rcases hi with rfl|rfl|rfl|rfl <;> simp [inputStore])
    (by intro i hi h0; simp [inputStore,h0]),run_mvL (by decide : (5:Fin 42) ≠ 2),run_putW,run_putW]
  rw [run_frmL_full 8 N [6,5,3] _ (by decide) (by decide) (by
    intro i hi; simp at hi; rcases hi with rfl|rfl|rfl <;> simp [ld,updApp] <;> omega)]
  rw [run_frmL_full 9 N [7,2,4] _ (by decide) (by decide) (by
    intro i hi; simp at hi; rcases hi with rfl|rfl|rfl <;> simp [ld,updApp,clrL] <;> omega)]
  rw [run_frmL 41 (8*N+8) [8,9,10] _ (by decide) (by decide) (by
    intro i hi; simp at hi; rcases hi with rfl|rfl|rfl <;> simp [ld,updApp,clrL,GGM.length_encodeTuple'] <;> omega)]
  simp [ld,updApp,clrL,inputStore]

end Foundations.NonceTagJobs
