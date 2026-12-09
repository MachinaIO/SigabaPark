import Definitions.Def_Foundations_GlueP_Bounded
import Definitions.Def_Foundations_FSPostTape
import Definitions.Def_Foundations_HashSign_SParse

/-! # Total transcript decoder for ROM packet machines
The tape re-encodes all three fields and compares the result with the original
word. Any missing field, truncated frame or trailing bit produces the same
three empty fields as the trusted protocol decoder. -/
namespace Foundations.FSTripleNormalize
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MultiTapeTM GlueP ElGamalM GGMHM
abbrev W := List Bool
def fields (w : W) := [unframe w,unframe (dropFrame w),unframe (dropFrame (dropFrame w))]
def code (n : ℕ) : Prog 42 :=
  .prim (.copy 1 0) ⨾ rdN 2 0 39 (n+1) ⨾ rdN 3 0 39 (n+1) ⨾ rdN 4 0 39 (n+1) ⨾
    frmL 5 n [2,3,4] ⨾ .prim (.eq 5 1 6) ⨾ .ifBit 6 (.prim (.copy 41 1)) (putW 41 (encodeTuple [[],[],[]]))
noncomputable def machine (n : ℕ) := boundedM (code n) n
theorem flags (n : ℕ) : (code n).LoopFree ∧ (code n).CoinFree := by
  have a := cf_rdN (2 : Fin 42) 0 39 (n+1)
  have b := cf_rdN (3 : Fin 42) 0 39 (n+1)
  have c := cf_rdN (4 : Fin 42) 0 39 (n+1)
  have f := cf_frmL (5 : Fin 42) n [2,3,4]
  have g : (putW (41 : Fin 42) (encodeTuple [[],[],[]])).CoinFree := by unfold CoinFree;decide
  simp only [CoinFree] at *
  simp [code,LoopFree,coinFreeB,lf_rdN,lf_frmL,loopFree_putW,a,b,c,f,g]
theorem head_le : ∀ w : W,(unframe w).length≤w.length
  | true::b::xs => by have := head_le xs;simp only [unframe,List.length_cons];omega
  | [] | [true] | false::_ => by simp [unframe]
theorem canonical (w : W) :
    encodeTuple (decodeTuple 3 w)=if encodeTuple (fields w)=w then w else encodeTuple [[],[],[]] := by
  split
  · rename_i eq
    rw [←eq,show 3=(fields w).length from rfl,decodeTuple_encodeTuple]
  · rename_i ne
    have bad : ¬ ∃ xs : List W,xs.length=3 ∧ encodeTuple xs=w := by
      rintro ⟨xs,h,rfl⟩
      obtain ⟨a,b,c,rfl⟩ := List.length_eq_three.mp h
      exact ne (by simp [fields,encodeTuple_cons,encodeTuple_nil])
    simp [decodeTuple,bad,List.replicate_succ]
theorem law (n : ℕ) (w : W) (len : w.length≤n) :
    (machine n).run w=PMF.pure (encodeTuple (decodeTuple 3 w)) := by
  rw [machine,run_boundedM _ (flags ..).1 (flags ..).2,List.take_of_length_le (by omega : w.length≤n+1),canonical]
  simp only [code,run_seq,run_prim]
  have d := HashSignS.length_dropFrame_le w
  have dd := HashSignS.length_dropFrame_le (dropFrame w)
  have h1 := head_le w;have h2 := head_le (dropFrame w);have h3 := head_le (dropFrame (dropFrame w))
  rw [HashSignS.run_rdN_gen (o:=2) (x:=0) (d:=39) (by decide) (by decide) (by decide) _ _
    (by simp [Prim.apply,inputStore]) (by simp [Prim.apply,inputStore];omega)]
  rw [HashSignS.run_rdN_gen (o:=3) (x:=0) (d:=39) (by decide) (by decide) (by decide) _ _
    (by simp [Prim.apply,inputStore]) (by simp [Prim.apply,inputStore];omega)]
  rw [HashSignS.run_rdN_gen (o:=4) (x:=0) (d:=39) (by decide) (by decide) (by decide) _ _
    (by simp [Prim.apply,inputStore]) (by simp [Prim.apply,inputStore];omega)]
  rw [run_frmL_full 5 n [2,3,4] _ (by decide) (by decide) (by
    intro j hj;simp at hj;rcases hj with rfl|rfl|rfl <;> simp [Prim.apply,inputStore] <;> omega)]
  by_cases e : encodeTuple (fields w)=w <;>
    simp (config:={decide:=true}) [run_ifBit,run_prim,Prim.apply,inputStore,clrL,fields,run_putW,hd] at e ⊢ <;> simp [e]

theorem cost (n : ℕ) : (machine n).cost≤(KM + 6*3^42*65*241)*(100*(n+1))^2 := by
  apply (cost_boundedM_le _ (flags n).1 _).trans
  apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
  simp [code,pcount,pcount_rdN,pcount_frmL,pcount_putW,GGM.length_encodeTuple'];omega
end Foundations.FSTripleNormalize
