import Definitions.Def_Foundations_OneAssociatedRequest

/-! Close the one-signature exchange by decoding its retained associated-data
pair, transmitting the signed ciphertext, and installing the sole replay row. -/
namespace Foundations.OneAssociatedExchangeTape
open SigabaNeo Tape Tape.Prog Cslib Turing HashSignS EtMR EtMM GlueP GGMHM NumberKit
open SaltedForwardViews (ready)
open OneAssociatedGame (W)
def finish (N : ℕ) : Prog 42 :=
  rdL 4 8 (N+1) [3,5] ⨾ frmL 1 N [3,37] ⨾ .prim (.copy 6 1) ⨾
    frmL 7 (4*N+2) [6,5] ⨾ frmL 2 (10*N+6) [7] ⨾ keepP [1,2]
theorem shape (N : ℕ) : (finish N).LoopFree ∧ (finish N).CoinFree := by
  refine ⟨⟨lf_rdL ..,lf_frmL ..,trivial,lf_frmL ..,lf_frmL ..,lf_keepP _⟩,?_⟩
  simp only [finish,CoinFree,coinFreeB,Bool.and_eq_true_iff]
  exact ⟨cf_rdL ..,cf_frmL ..,trivial,cf_frmL ..,cf_frmL ..,cf_keepP _⟩
theorem law (N : ℕ) (req c d tag : W) (hc : c.length≤N) (hd : d.length≤N) (ht : tag.length≤N) :
    let w := encodeTuple [c,tag]
    (finish N).run (Function.update (ready (encodeTuple [c,d]) req) 37 tag)=
      lv w (encodeTuple [encodeTuple [w,d]]) := by
  intro w
  simp only [finish,run_seq,run_prim]
  rw [run_rdL (by decide) (N+1) [3,5] [c,d] [] _ rfl (by decide) (by decide) (by simp;omega) (by simp [ready]) (by rfl)]
  rw [run_frmL_full 1 N [3,37] _ (by decide) (by decide) (by simp [updApp,ready,vQ,hc,ht])]
  rw [run_frmL_full 7 (4*N+2) [6,5] _ (by decide) (by decide) (by
    simp [Prim.apply,updApp,clrL,ready,vQ,GGM.length_encodeTuple'];omega)]
  rw [run_frmL_full 2 (10*N+6) [7] _ (by decide) (by decide) (by
    simp [Prim.apply,updApp,clrL,ready,vQ,GGM.length_encodeTuple'];omega)]
  apply keep_eq
  · intro i hi;simp at hi;rcases hi with rfl|rfl <;> simp [Prim.apply,updApp,clrL,ready,vQ,lv,w]
  · intro i hi;simp [lv] at *;grind

end Foundations.OneAssociatedExchangeTape
