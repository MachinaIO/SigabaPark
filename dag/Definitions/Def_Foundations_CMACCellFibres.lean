import Definitions.Def_Foundations_CMACSymbolicPrefix
import Definitions.Def_Foundations_CMACQuadraticFibre

/-! Each distinct pair of symbolic CMAC cells agrees on at most four seeds. -/
namespace Foundations.CMACCellFibres
open SigabaNeo Cslib EncodedPRF PrefixCBCExpansion CMACSymbolicPrefix
def bit {n} (b : Bool) (s : Block n) : Block n := if b then s else 0
def vector {n} (r : List Bool) (a b c : Bool) (s : Block n) :=
  let d := CMACMaskPermutation.mask r s
  bit a s + (bit b d + bit c (CMACMaskPermutation.mask r d))
def value {n} (r : List Bool) (s : Block n) (v : Cell n) :=
  v.value + vector r v.seed (decide (v.finalClass=some true)) (decide (v.finalClass=some false)) s
theorem gated_word {n} (b : Bool) (s : Block n) :
    CMACQuadraticFibre.gated b (PRF.funWord s)=PRF.funWord (bit b s) := by
  cases b <;> simp [CMACQuadraticFibre.gated,bit,PRF.funWord,List.map_ofFn]
  · change List.replicate n false=List.ofFn (fun _ : Fin n => false);simp
  · rfl

theorem high {n} (r : List Bool) (hr : r.length+1=n) (a b : Bool) (s : Block n) :
    CMACQuadraticFibre.poly a b (r++[true]) s=PRF.funWord (vector r a b true s) := by
  simp only [CMACQuadraticFibre.poly,CMACQuadraticFibre.combine,
    ←CMACMaskPermutation.inverse_image r hr,gated_word,IndexedParityTape.xor,vector,bit,ite_true]

theorem bound {n} (r : List Bool) (hr : r.length+1=n) (a b c : Bool) (nz : a || b || c) (w : Block n) :
    (Finset.univ.filter (fun s => vector r a b c s=w)).card≤4 := by
  classical
  cases c
  · cases b
    · cases a
      · contradiction
      · apply le_trans _ (by decide : 1≤4)
        apply Finset.card_le_one.mpr
        intro x hx y hy
        simpa [vector,bit] using (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm
    · cases a
      · have inj := CMACMaskPermutation.inj r hr
        have small : (Finset.univ.filter (fun s : Block n => CMACMaskPermutation.mask r s=w)).card≤1 := by
          apply Finset.card_le_one.mpr
          intro x hx y hy
          exact inj ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
        simpa [vector,bit] using small.trans (by decide : 1≤4)
      · apply le_trans _ ((CMACShiftFibre.fibre r hr w).trans (by decide : 2≤4))
        apply Finset.card_le_card
        intro x hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa [vector,bit,CMACShiftFibre.shift] using (Finset.mem_filter.mp hx).2⟩
  · apply le_trans _ (CMACQuadraticFibre.fibre (n:=n) (by omega) a b (r++[true]) (PRF.funWord w))
    apply Finset.card_le_card
    intro s hs
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(high r hr a b s).trans (congrArg PRF.funWord (Finset.mem_filter.mp hs).2)⟩

private theorem bit_add {n} (a b : Bool) (s : Block n) :
    bit a s+bit b s=bit (a ^^ b) s := by cases a <;> cases b <;> simp [bit,BitString.add_self]

theorem combine {n} (r : List Bool) (a b c d e f : Bool) (s : Block n) :
    vector r a b c s+vector r d e f s=vector r (a ^^ d) (b ^^ e) (c ^^ f) s := by
  dsimp only [vector]
  rw [←bit_add,←bit_add b e,←bit_add c f]
  abel

theorem cell {n} (r : List Bool) (hr : r.length+1=n) (u v : Cell n) (ne : u≠v) :
    (Finset.univ.filter (fun s => value r s u=value r s v)).card≤4 := by
  classical
  let b (u : Cell n) := decide (u.finalClass=some true)
  let c (u : Cell n) := decide (u.finalClass=some false)
  let a' := u.seed ^^ v.seed
  let b' := b u ^^ b v
  let c' := c u ^^ c v
  by_cases nz : (a' || b' || c')=true
  · apply le_trans _ (bound r hr a' b' c' nz (u.value+v.value))
    apply Finset.card_le_card
    intro s hs
    have eq := (Finset.mem_filter.mp hs).2
    let x := vector r u.seed (b u) (c u) s
    let y := vector r v.seed (b v) (c v) s
    change u.value+x=v.value+y at eq
    apply Finset.mem_filter.mpr;refine ⟨Finset.mem_univ _,?_⟩
    change vector r _ _ _ _=_
    rw [←combine]
    change x+y=u.value+v.value
    calc x+y = (u.value+u.value)+(x+y) := by rw [BitString.add_self,zero_add]
         _ = u.value+(u.value+x)+y := by abel
         _ = u.value+(v.value+y)+y := by rw [eq]
         _ = u.value+v.value+(y+y) := by abel
         _ = _ := by rw [BitString.add_self,add_zero]
  · have tags : u.seed=v.seed ∧ u.finalClass=v.finalClass := by
      have aux (i k : Bool) (j l : Option Bool)
          (h : !((i ^^ k) || (decide (j=some true) ^^ decide (l=some true)) ||
            (decide (j=some false) ^^ decide (l=some false)))) : i=k ∧ j=l := by decide +revert
      apply aux;simpa [a',b',c',b,c] using nz
    have empty : (Finset.univ.filter (fun s => value r s u=value r s v))=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro s hs
      have eq := (Finset.mem_filter.mp hs).2
      simp only [value,tags.1,tags.2,add_left_inj] at eq
      exact ne (by cases u;cases v;simp_all)
    rw [empty];simp
end Foundations.CMACCellFibres
