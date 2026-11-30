import Definitions.Def_Foundations_NonceRouteCost
import Definitions.Def_Foundations_NonceRoutePacket

namespace Foundations.NonceRoutePrepare
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing ElGamalM GGMHM GlueP NonceSealTape

def yes (N : ℕ) : Prog 42 :=
  rdL 3 39 (width N) [4,5,6,7] ⨾ .prim (.copy 10 7) ⨾ frmL 8 (width N) [10] ⨾
    mvL 8 2 (width N) ⨾ .prim (.copy 10 7) ⨾ frmL 9 (width N) [4,5,10] ⨾
    frmL 11 (width N) [1,6,7,8] ⨾ frmL 41 (width N) [9,11]

def no (N : ℕ) : Prog 42 :=
  frmL 11 (width N) [4,5,6,2] ⨾ frmL 41 (width N) [7,11]

def program (N : ℕ) : Prog 42 := .ifBit 1 (yes N) (no N)
noncomputable def machine (N : ℕ) := parseM [1,2,3] (program N) (width N) (width N)

theorem shape (N : ℕ) : (program N).LoopFree ∧ (program N).CoinFree := by
  refine ⟨⟨⟨lf_rdL ..,trivial,lf_frmL ..,lf_mvL ..,trivial,lf_frmL ..,lf_frmL ..,lf_frmL ..⟩,
    lf_frmL ..,lf_frmL ..⟩,?_⟩
  simp only [program,yes,no,CoinFree,coinFreeB,Bool.and_eq_true_iff]
  exact ⟨⟨cf_rdL ..,trivial,cf_frmL ..,cf_mvL ..,trivial,cf_frmL ..,cf_frmL ..,cf_frmL ..⟩,cf_frmL ..,cf_frmL ..⟩

theorem admitted (N : ℕ) (st l r d iv : W) (hs : st.length ≤ N) (hl : l.length ≤ N)
    (hr : r.length ≤ N) (had : d.length ≤ N) (hi : iv.length ≤ N) :
    (machine N).run (encodeTuple [[true],st,encodeTuple [l,r,d,iv]]) =
      PMF.pure (encodeTuple [encodeTuple [l,r,iv],
        encodeTuple [[true],d,iv,MultiTapeTM.frame iv ++ st]]) := by
  rw [machine,run_parseM _ (by unfold Reserved; decide) _ (shape ..).1 (shape ..).2 _ _ _ rfl
    (by intro z hz; simp at hz; rcases hz with rfl|rfl|rfl <;> simp [GGM.length_encodeTuple',width] <;> omega)
    (by simp [GGM.length_encodeTuple',width]; omega)]
  congr 1
  simp only [program,run_ifBit,ld,updApp,Function.update_of_ne,Function.update_self,List.nil_append,hd,List.headD_cons,ite_true]
  simp only [yes,run_seq]
  rw [run_rdL (by decide) (width N) [4,5,6,7] [l,r,d,iv] [] _ rfl (by decide) (by decide)
    (by intro w hw; simp at hw; rcases hw with rfl|rfl|rfl|rfl <;> simp [width] <;> omega)
    (by simp) (by simp)]
  rw [run_prim]
  rw [run_frmL_full 8 (width N) [10] _ (by decide) (by decide) (by
    intro i hi; simp at hi; rcases hi with rfl <;>
      simp [ld,updApp,clrL,Prim.apply,Function.update_apply,GGM.length_encodeTuple',width,length_frame] <;> omega)]
  rw [run_mvL (by decide),run_prim]
  rw [run_frmL_full 9 (width N) [4,5,10] _ (by decide) (by decide) (by
    intro i hi; simp at hi; rcases hi with rfl|rfl|rfl <;>
      simp [ld,updApp,clrL,Prim.apply,Function.update_apply,GGM.length_encodeTuple',width,length_frame] <;> omega)]
  rw [run_frmL_full 11 (width N) [1,6,7,8] _ (by decide) (by decide) (by
    intro i hi; simp at hi; rcases hi with rfl|rfl|rfl|rfl <;>
      simp [ld,updApp,clrL,Prim.apply,Function.update_apply,GGM.length_encodeTuple',width,length_frame] <;> omega)]
  rw [run_frmL_full 41 (width N) [9,11] _ (by decide) (by decide) (by
    intro i hi; simp at hi; rcases hi with rfl|rfl <;>
      simp [ld,updApp,clrL,Prim.apply,Function.update_apply,GGM.length_encodeTuple',width,length_frame] <;> omega)]
  simp [ld,updApp,clrL,Prim.apply,Function.update_apply,encodeTuple_cons,encodeTuple_nil,width,
    List.take_of_length_le (show st.length ≤ 64*(N+1) by omega)]

theorem rejected (N : ℕ) (st q : W) (hs : st.length ≤ N) (hq : q.length ≤ N) :
    (machine N).run (encodeTuple [[],st,q]) =
      PMF.pure (encodeTuple [[],encodeTuple [[],[],[],st]]) := by
  rw [machine,run_parseM _ (by unfold Reserved; decide) _ (shape ..).1 (shape ..).2 _ _ _ rfl
    (by intro z hz; simp at hz; rcases hz with rfl|rfl|rfl <;> simp [GGM.length_encodeTuple',width] <;> omega)
    (by simp [GGM.length_encodeTuple',width]; omega)]
  congr 1
  simp only [program,run_ifBit,ld,updApp,Function.update_of_ne,Function.update_self,List.nil_append,hd,List.headD_nil,ite_false]
  simp only [no,run_seq]
  rw [run_frmL_full 11 (width N) [4,5,6,2] _ (by decide) (by decide) (by
    intro i hi; simp at hi; rcases hi with rfl|rfl|rfl|rfl <;>
      simp [ld,updApp,clrL,Prim.apply,Function.update_apply,GGM.length_encodeTuple',width,length_frame] <;> omega)]
  rw [run_frmL_full 41 (width N) [7,11] _ (by decide) (by decide) (by
    intro i hi; simp at hi; rcases hi with rfl|rfl <;>
      simp [ld,updApp,clrL,Prim.apply,Function.update_apply,GGM.length_encodeTuple',width,length_frame] <;> omega)]
  simp [ld,updApp,clrL,Prim.apply,Function.update_apply]

theorem cost (N : ℕ) : (machine N).cost ≤ glueBudget N := by
  apply (cost_parseM_le _ (shape N).1 _ _).trans
  apply Nat.mul_le_mul_left; apply Nat.pow_le_pow_left
  simp [program,yes,no,pcount,pcount_rdL,pcount_mvL,pcount_frmL,width]; omega

end Foundations.NonceRoutePrepare
