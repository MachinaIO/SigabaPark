import Definitions.Def_Foundations_NonceSealEncrypt
import Definitions.Def_Foundations_HashAuthTape
import Definitions.Def_Foundations_HashSign_SParse

namespace Foundations.NonceOpenNormalize
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MultiTapeTM GlueP ElGamalM GGMHM NonceSealTape

def left (w : W) := unframe w
def right (w : W) := unframe (dropFrame w)
def tag (w : W) := [decide (encodeTuple [left w,right w] = w)]
def fields (ap key w d iv : W) := encodeTuple [key,ap,left w,right w,d,iv,tag w]
def fallback (e : ℕ) := encodeTuple [unary e,[],[],[],[],[],[false]]

theorem bounded_left : ∀ w : W, (left w).length ≤ w.length
  | true :: _ :: xs => by simp only [left,unframe,List.length_cons]; have := bounded_left xs; unfold left at this; omega
  | [] | [true] | false :: _ => by simp [left,unframe]
theorem bounded_right (w : W) : (right w).length ≤ w.length :=
  (bounded_left (dropFrame w)).trans (HashSignS.length_dropFrame_le w)

def core (B : ℕ) : Prog 42 :=
  .prim (.copy 8 3) ⨾ rdN 6 8 39 (B+1) ⨾ rdN 7 8 39 (B+1) ⨾
  .prim (.copy 9 6) ⨾ .prim (.copy 10 7) ⨾ frmL 11 B [9,10] ⨾ .prim (.eq 11 3 12) ⨾
  frmL 41 (B+1) [2,1,6,7,4,5,12]
def program (B : ℕ) := parseP [1,2,3,4,5] (core B) (B+1)
noncomputable def machine (B e : ℕ) := HashAuthTape.guarded (program B) B (fallback e)

theorem shapes (B : ℕ) : (program B).LoopFree ∧ (program B).CoinFree := by
  refine ⟨lf_parseP (Q := core B) _ ⟨trivial,lf_rdN ..,lf_rdN ..,trivial,trivial,lf_frmL ..,trivial,lf_frmL ..⟩ _,?_⟩
  simp only [program,parseP,core,Prog.CoinFree,Prog.coinFreeB,Bool.and_eq_true_iff,Bool.true_eq]
  exact ⟨cf_rdL ..,trivial,cf_rdN ..,cf_rdN ..,trivial,trivial,cf_frmL ..,trivial,cf_frmL ..⟩

theorem run (B : ℕ) (ap key w d iv : W) (h : (encodeTuple [ap,key,w,d,iv]).length ≤ B) :
    (program B).run (inputStore 0 (encodeTuple [ap,key,w,d,iv])) 41 = fields ap key w d iv := by
  have len := h
  simp [GGM.length_encodeTuple'] at len
  have hl := bounded_left w
  have hr := bounded_right w
  have hf := HashSignS.length_dropFrame_le w
  simp only [program,parseP,core,run_seq,run_prim]
  rw [run_rdL (x:=0) (d:=39) (by decide) _ [1,2,3,4,5] [ap,key,w,d,iv] [] _ rfl
    (by decide) (by decide) (by intro z hz; simp at hz; rcases hz with rfl|rfl|rfl|rfl|rfl <;> omega)
    (by simp [inputStore]) (by simp [inputStore])]
  rw [HashSignS.run_rdN_gen (o:=6) (x:=8) (d:=39) (by decide) (by decide) (by decide) _ _
    (by simp [Prim.apply,inputStore,updApp]) (by simp [Prim.apply,inputStore,updApp]; omega)]
  rw [HashSignS.run_rdN_gen (o:=7) (x:=8) (d:=39) (by decide) (by decide) (by decide) _ _
    (by simp [Prim.apply,inputStore,updApp]) (by simp [Prim.apply,inputStore,updApp]; omega)]
  unfold left at hl; unfold right at hr
  rw [run_frmL_full 11 B [9,10] _ (by decide) (by decide) (by
    intro i hi; simp at hi; rcases hi with rfl|rfl <;> simp [Prim.apply,inputStore,updApp] <;> omega)]
  rw [run_frmL_full 41 (B+1) [2,1,6,7,4,5,12] _ (by decide) (by decide) (by
    intro i hi; simp at hi; rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [Prim.apply,inputStore,updApp,clrL] <;> omega)]
  by_cases he : encodeTuple [unframe w,unframe (dropFrame w)] = w <;> simp [fields,tag,left,right,updApp,inputStore,Prim.apply,clrL,he]

theorem law (B e : ℕ) (ap key w d iv : W) :
    (machine B e).run (encodeTuple [ap,key,w,d,iv]) = PMF.pure
      (if (encodeTuple [ap,key,w,d,iv]).length ≤ B then fields ap key w d iv else fallback e) := by
  rw [machine,HashAuthTape.guarded_run _ (shapes ..).1 (shapes ..).2]
  split <;> simp_all [run]

theorem honest (c t : W) : left (encodeTuple [c,t]) = c ∧ right (encodeTuple [c,t]) = t ∧
    tag (encodeTuple [c,t]) = [true] := by
  simp [left,right,tag,encodeTuple_cons,encodeTuple_nil]

theorem invalid (w : W) (h : ¬ ∃ c t : W, w = encodeTuple [c,t]) : tag w = [false] := by
  have hn : encodeTuple [left w,right w] ≠ w := fun e => h ⟨_,_,e.symm⟩
  simp [tag,hn]

def budget (B e : ℕ) := (GGMHM.KM+6*3^42*65*241)*(256*(B+e+1))^2
theorem cost (B e : ℕ) : (machine B e).cost ≤ budget B e := by
  apply (cost_boundedM_le _ (HashAuthTape.guarded_shape _ (shapes B).1 (shapes B).2 B (fallback e)).1 _).trans
  apply Nat.mul_le_mul_left; apply Nat.pow_le_pow_left
  simp [HashAuthTape.guardedP,program,parseP,core,pcount,pcount_dropL,pcount_putW,pcount_frmL,pcount_rdL,
    pcount_rdN,fallback,GGM.length_encodeTuple',unary]; omega

end Foundations.NonceOpenNormalize
