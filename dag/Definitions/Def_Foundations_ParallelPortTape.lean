import Definitions.Def_Foundations_ParallelLiveTag
import Definitions.Def_Foundations_ParallelOuterCache

/-! Tape operations for the sampled PMAC caller. Tape 39 holds the remaining
packets, tape 1 the running XOR, and tape 2 the preserved sampling state. -/
namespace Foundations.ParallelPortTape
open SigabaNeo Tape Tape.Prog Cslib Turing MRoutine ElGamalM EtMR GlueP CTRR
abbrev W := List Bool
def V (st r a : W) := Function.update (lv a st) 39 r
def pre (d C : ℕ) : Prog 42 :=
  mvL 40 39 d ⨾ .prim (.copy 3 2) ⨾ .prim (.tail 3) ⨾ mvL 40 3 C
def frame (u : Fin 42) (D n : ℕ) : Prog 42 :=
  frmN 36 u D ⨾ NumberKit.emitW 36 (List.replicate n true)
def add : Prog 42 := .prim (.carry OTP.xorOp 1 37) ⨾ keepP [1,2,39]
def deliver : Prog 42 := .prim (.copy 1 37) ⨾ keepP [1,2]
def beginP (n : ℕ) := putW (1:Fin 42) (List.replicate n false)
def P (st r a x : W) := Function.update (V st r a) 40 x
def inView (st r a x y : W) := Function.update (P st r a x) 41 y
def req (n : ℕ) (st r a x y : W) := Function.update (P st r a x) 36 (MultiTapeTM.frame y++List.replicate n true)
theorem preFlags (d C : ℕ) : (pre d C).LoopFree ∧ (pre d C).CoinFree :=
  ⟨⟨lf_mvL ..,trivial,trivial,lf_mvL ..⟩,cf_seq2 (cf_mvL ..) (cf_seq2 rfl (cf_seq2 rfl (cf_mvL ..)))⟩
theorem frameFlags (u : Fin 42) (D n : ℕ) : (frame u D n).LoopFree ∧ (frame u D n).CoinFree :=
  ⟨⟨lf_frmN ..,DHM.lf_emitW ..⟩,cf_seq2 (cf_frmN ..) (NumberKit.coinFree_emitW ..)⟩
theorem unpack (d C : ℕ) (st r a : W) (hs : st.tail.length≤C) :
    (pre d C).run (V st r a)=P st (r.drop d) a (r.take d++st.tail) := by
  simp only [pre,run_seq,run_mvL (by decide : (40:Fin 42)≠39),run_mvL (by decide : (40:Fin 42)≠3),run_prim,Prim.apply]
  funext i
  simp [V,P,lv,Function.update_apply,List.take_of_length_le hs,List.drop_eq_nil_of_le hs]
  split_ifs <;> simp_all
theorem ask (D n : ℕ) (st r a x y : W) (hy : y.length≤D) :
    (frame 41 D n).run (inView st r a x y)=req n st r a x y := by
  rw [frame,run_seq,run_frmN (by decide : (36:Fin 42)≠41) _ _ (by simpa [inView] using hy),NumberKit.run_emitW]
  funext i
  simp [V,P,inView,req,lv,Function.update_apply]
  split_ifs <;> simp_all
theorem save (n : ℕ) (st r a x y h : W) :
    add.run (Function.update (req n st r a x y) 37 h)=V st r (OTP.xorWord a h) := by
  funext i
  simp only [add,run_seq,run_prim,Prim.apply,run_keepP]
  simp [V,P,req,lv,Function.update_apply,OTP.xorWord]
  split_ifs <;> simp_all
def finalView (n : ℕ) (st r a : W) := Function.update (V st r []) 36 (MultiTapeTM.frame a ++ List.replicate n true)
theorem last (n : ℕ) (st r a : W) (ha : a.length≤n) :
    (frame 1 n n).run (V st r a)=finalView n st r a := by
  rw [frame,run_seq,run_frmN (by decide : (36:Fin 42)≠1) _ _ (by simpa [V,lv] using ha),NumberKit.run_emitW]
  funext i
  simp [V,finalView,lv,Function.update_apply]
  split_ifs <;> simp_all
theorem done (n : ℕ) (st r a h : W) :
    deliver.run (Function.update (finalView n st r a) 37 h)=lv h st := by
  funext i
  simp only [deliver,run_seq,run_prim,Prim.apply,run_keepP]
  simp [V,finalView,lv,Function.update_apply]
  split_ifs <;> simp_all
end Foundations.ParallelPortTape
