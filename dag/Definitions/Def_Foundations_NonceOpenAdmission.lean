import Definitions.Def_Foundations_NonceSealTape
import Definitions.Def_Foundations_ElGamal_EncKitMain

namespace Foundations.NonceOpenAdmission
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog GlueP ElGamalM GGMHM NonceSealTape

def flag (lens : Finset ℕ) (c d f : W) := if (encodeTuple [c,d]).length ∈ lens then f else [false]
noncomputable def core (N : ℕ) (lens : Finset ℕ) : Prog 42 :=
  .prim (.copy 8 3) ⨾ .prim (.copy 9 5) ⨾ frmL 10 (width N) [8,9] ⨾ setZero 10 ⨾
    lookupP 10 11 12 13 (ElGamalE.tblL lens) [] ⨾ .ifBit 13 (Prog.nop 7) (putW 7 [false]) ⨾
    frmL 41 (width N) [1,2,3,4,5,6,7]
noncomputable def machine (N : ℕ) (lens : Finset ℕ) := parseM [1,2,3,4,5,6,7] (core N lens) (width N) (width N)

theorem shape (N : ℕ) (lens : Finset ℕ) : (core N lens).LoopFree ∧ (core N lens).CoinFree := by
  refine ⟨⟨trivial,trivial,lf_frmL ..,trivial,loopFree_lookupP ..,⟨trivial,loopFree_putW ..⟩,lf_frmL ..⟩,?_⟩
  simp only [core,Prog.CoinFree,Prog.coinFreeB,Bool.and_eq_true_iff]
  exact ⟨trivial,trivial,cf_frmL ..,rfl,coinFree_lookupP ..,⟨rfl,coinFree_putW ..⟩,cf_frmL ..⟩

theorem law (N : ℕ) (lens : Finset ℕ) (k ap c t d iv f : W)
    (hk : k.length ≤ N) (ha : ap.length ≤ N) (hc : c.length ≤ N) (ht : t.length ≤ N)
    (hd : d.length ≤ N) (hi : iv.length ≤ N) (hf : f.length ≤ N) :
    (machine N lens).run (encodeTuple [k,ap,c,t,d,iv,f]) =
      PMF.pure (encodeTuple [k,ap,c,t,d,iv,flag lens c d f]) := by
  rw [machine,run_parseM _ (by unfold Reserved; decide) _ (shape ..).1 (shape ..).2 _ _ _ rfl
    (by intro z hz; simp at hz; rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> unfold width <;> omega)
    (by simp [GGM.length_encodeTuple',width]; omega)]
  apply congrArg PMF.pure
  simp only [core,run_seq,run_prim]
  rw [run_frmL_full 10 (width N) [8,9] _ (by decide) (by decide) (by
    intro i hi; simp at hi; rcases hi with rfl|rfl <;> simp [Prim.apply,ld,updApp,width] <;> omega)]
  rw [run_setZero,run_lookupP (by decide) (by decide) (by decide) (by decide) (by decide),run_ifBit]
  simp only [Prim.apply,ld,updApp,Function.update_apply]
  simp [clrL,ElGamalE.lookupV_tblL]
  split <;> simp_all only [flag,Prog.run_putW] <;>
    rw [run_frmL_full 41 (width N) [1,2,3,4,5,6,7] _ (by decide) (by decide) (by
      intro i hi'; simp at hi'; rcases hi' with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp [Prim.apply,Prog.nop,width,clrL] <;> omega)] <;>
    simp_all [Prim.apply,Prog.nop,clrL,flag,hd]

def budget (N : ℕ) (lens : Finset ℕ) := KM*(256*(width N+1) + lens.card*(lens.sup id+5)+1)^2
theorem cost (N : ℕ) (lens : Finset ℕ) : (machine N lens).cost ≤ budget N lens := by
  have hh := ElGamalE.lookCount_tblL lens (lens.sup id) (fun i hi => Finset.le_sup (f:=id) hi)
  apply (cost_parseM_le _ (shape ..).1 _ _).trans
  apply Nat.mul_le_mul_left; apply Nat.pow_le_pow_left
  simp [core,pcount,pcount_putW,pcount_frmL,pcount_lookupP,setZero,Prog.nop,width] <;> omega

end Foundations.NonceOpenAdmission
