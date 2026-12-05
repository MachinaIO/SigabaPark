import Definitions.Def_Foundations_FSCacheTape
import Definitions.Def_Foundations_Compose

/-! # Challenge sampling for the GS share-proof tape
The framed simulator input preserves the fresh challenge beside the simulator
response for programming. The challenge writer follows the FSSimPacket layout. -/
namespace Foundations.ThresholdGSProofChallengeTape
open SigabaNeo Cslib Turing SigabaNeo.Tape SigabaNeo.Tape.Prog ROM ElGamalM GlueP GGMHM
def room (n : ℕ) := 32*(n+1)
def code (n : ℕ) : Prog 42 := .prim (.copy 3 38) ⨾ frmL 4 (room n) [1,2,3] ⨾ frmL 41 (room n) [4,38]
theorem shape (n : ℕ) : (code n).LoopFree ∧ (code n).CoinFree := by
  have a := cf_frmL (4 : Fin 42) (room n) [1,2,3];have b := cf_frmL (41 : Fin 42) (room n) [4,38]
  simp only [CoinFree] at *
  simp [code,LoopFree,coinFreeB,lf_frmL,a,b]
noncomputable def headM (n ℓ : ℕ) := parseCM [1,2] ℓ (code n) (room n) (room n)
def arg (w y c : Word) := encodeTuple [encodeTuple [w,y,c],c]

theorem prepare (n ℓ : ℕ) (w y : Word) (hw : w.length≤n) (hy : y.length≤n) (hℓ : ℓ≤n) :
    (headM n ℓ).run (encodeTuple [w,y])=(uniformWord ℓ).map (arg w y) := by
  rw [headM,run_parseCM _ (by unfold Reserved;decide) _ _ (shape n).1 (shape n).2 _ _ _ rfl
    (by simp [room];omega) (by simp [room,encodeTuple_cons,encodeTuple_nil];omega)]
  apply Probability.PMF.map_congr_on_support
  intro c hc
  have hl := BitString.length_of_mem_support_uniformList hc
  simp only [code,run_seq,run_prim]
  rw [run_frmL_full 4 (room n) [1,2,3] _ (by decide) (by decide) (by
    simp [Prim.apply,ld,updApp,Function.update_apply,room];omega)]
  rw [run_frmL_full 41 (room n) [4,38] _ (by decide) (by decide) (by
    simp [clrL,Prim.apply,ld,updApp,Function.update_apply,room,encodeTuple_cons,encodeTuple_nil];omega)]
  simp [arg,clrL,Prim.apply,ld,updApp,Function.update_apply]

noncomputable def sampler (M : Machine) (n ℓ : ℕ) := (headM n ℓ).andThenLin (Carry.onFirst M (room n))

end Foundations.ThresholdGSProofChallengeTape
