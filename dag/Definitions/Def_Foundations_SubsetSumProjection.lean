import Definitions.Def_Foundations_SubsetSumMask
import Mathlib.Algebra.Field.ZMod
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Bool

/-! Masked subset-sum instances can test a guess of the intersection size of
a secret seed and a public Boolean vector. At prime modulus every incorrect
residue gives the exact uniform challenge. -/
namespace Foundations.SubsetSumProjection
open Cslib Cslib.Probability.PMF
variable {n q : ℕ} [NeZero q]
abbrev Weights (n q : ℕ) := Fin n → ZMod q
abbrev Instance (n q : ℕ) := Weights n q × ZMod q
def count (s r : Fin n → Bool) := ∑ i, if s i && r i then 1 else 0
def shift (r : Fin n → Bool) (z : ZMod q) : Weights n q := fun i => if r i then z else 0
def challenge (r : Fin n → Bool) (g : ℕ) (atg : Instance n q) (z : ZMod q) : Instance n q :=
  (atg.1 + shift r z,atg.2 + g*z)
noncomputable def planted (s : Fin n → Bool) :=
  (uniformOfFintype (Weights n q)).map (fun a => (a,BitString.SubsetSum.hash a s))
noncomputable def samples (s r : Fin n → Bool) (g : ℕ) :=
  (uniformOfFintype (Instance n q)).map (fun v => challenge r g (v.1,BitString.SubsetSum.hash v.1 s) v.2)

theorem count_le (s r : Fin n → Bool) : count s r ≤ n := by
  calc
    _ ≤ ∑ _i : Fin n, 1 := Finset.sum_le_sum (fun _ _ => by split <;> decide)
    _ = _ := by simp

theorem hash_shift (a : Weights n q) (s r : Fin n → Bool) (z : ZMod q) :
    BitString.SubsetSum.hash (a+shift r z) s = BitString.SubsetSum.hash a s + (count s r : ZMod q)*z := by
  simp only [BitString.SubsetSum.hash,Pi.add_apply,ite_add_zero,Finset.sum_add_distrib,count,
    Nat.cast_sum,Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  cases h : s i <;> cases g : r i <;> simp [shift,h,g]

def shear (r : Fin n → Bool) : Instance n q ≃ Instance n q where
  toFun v := (v.1+shift r v.2,v.2)
  invFun v := (v.1-shift r v.2,v.2)
  left_inv v := by simp
  right_inv v := by simp

theorem decomposition (s r : Fin n → Bool) (g : ℕ) :
    samples (q := q) s r g = (uniformOfFintype (Instance n q)).map (fun v =>
      (v.1,BitString.SubsetSum.hash v.1 s + ((g : ZMod q)-(count s r : ZMod q))*v.2)) := by
  let f := fun v : Instance n q => (v.1,BitString.SubsetSum.hash v.1 s + ((g : ZMod q)-(count s r : ZMod q))*v.2)
  have e : (fun v : Instance n q => challenge r g (v.1,BitString.SubsetSum.hash v.1 s) v.2) = f ∘ shear r := by
    funext v
    apply Prod.ext
    · rfl
    · simp [f,shear,challenge,hash_shift]; ring
  rw [samples,e,← PMF.map_comp,uniformOfFintype_map_equiv]

theorem correct (s r : Fin n → Bool) : samples (q := q) s r (count s r) = planted s := by
  rw [decomposition]
  simp only [sub_self,zero_mul,add_zero]
  change ((uniformOfFintype _).map ((fun a => (a,BitString.SubsetSum.hash a s)) ∘ Prod.fst)) = _
  rw [← PMF.map_comp,uniformOfFintype_prod_map_fst]; rfl

theorem wrong [Fact q.Prime] (s r : Fin n → Bool) (g : ℕ) (h : (g : ZMod q) ≠ (count s r : ZMod q)) :
    samples (q := q) s r g = uniformOfFintype (Instance n q) := by
  let d := (g : ZMod q)-(count s r : ZMod q)
  have hd : d ≠ 0 := sub_ne_zero.mpr h
  let e : Instance n q ≃ Instance n q := {
    toFun := fun v => (v.1,BitString.SubsetSum.hash v.1 s + d*v.2)
    invFun := fun v => (v.1,(v.2-BitString.SubsetSum.hash v.1 s)/d)
    left_inv := by rintro ⟨a,z⟩; dsimp; apply congrArg (Prod.mk a); field_simp [hd]; ring
    right_inv := by rintro ⟨a,z⟩; dsimp; apply congrArg (Prod.mk a); field_simp [hd]; ring }
  rw [decomposition]
  exact uniformOfFintype_map_equiv e

def parity (s r : Fin n → Bool) := decide (count s r % 2 = 1)
def decode (b acc : Bool) := if acc then b else !b
noncomputable def predict (D : Instance n q → PMF Bool) (atg : Instance n q) (r : Fin n → Bool) :=
  (uniformOfFintype (Fin (n+1))).bind fun j => (uniformOfFintype Bool).bind fun b =>
    (uniformOfFintype (ZMod q)).bind fun z => (D (challenge r (2*j.val+b.toNat) atg z)).map (decode b)

theorem distribution (D : Instance n q → PMF Bool) (s r : Fin n → Bool) :
    (planted s).bind (fun atg => predict D atg r) =
    (uniformOfFintype (Fin (n+1))).bind fun j => (uniformOfFintype Bool).bind fun b =>
      ((samples s r (2*j.val+b.toNat)).bind D).map (decode b) := by
  simp only [planted,predict,PMF.bind_map,Function.comp_def]
  rw [PMF.bind_comm (uniformOfFintype (Weights n q)) (uniformOfFintype (Fin (n+1)))]
  congr 1
  funext j
  rw [PMF.bind_comm (uniformOfFintype (Weights n q)) (uniformOfFintype Bool)]
  congr 1
  funext b
  rw [samples,← uniformOfFintype_prod]
  simp [PMF.map_bind,PMF.bind_bind,PMF.bind_map,PMF.map_comp,Function.comp_def]

theorem decode_mass (D : PMF Bool) (b h : Bool) :
    ((D.map (decode b)) h).toReal = if b=h then (D true).toReal else 1-(D true).toReal := by
  have e := toReal_true_add_toReal_false D
  cases b <;> cases h <;> simp [PMF.map_apply,tsum_fintype,decode] <;> linarith

theorem parity_reduction [Fact q.Prime] (hq : 2*n+1<q) (s r : Fin n → Bool) (D : Instance n q → PMF Bool) :
    (((planted s).bind (fun atg => predict D atg r)) (parity s r)).toReal =
      1/2 + ((((planted s).bind D) true).toReal -
        (((uniformOfFintype (Instance n q)).bind D) true).toReal)/(2*(n+1)) := by
  classical
  let c := count s r
  have hc : c≤n := count_le s r
  let k : Fin (n+1) := ⟨c/2,by omega⟩
  let x := (((planted s).bind D) true).toReal
  let y := (((uniformOfFintype (Instance n q)).bind D) true).toReal
  have val (g : ℕ) (hg : g<q) :
      (((samples s r g).bind D) true).toReal = if g=c then x else y := by
    split
    · rename_i he; subst g; rw [correct]
    · rename_i he
      have hne : (g : ZMod q) ≠ (c : ZMod q) := fun e => he (by
        have ev := congrArg ZMod.val e
        simpa [ZMod.val_natCast,Nat.mod_eq_of_lt hg,Nat.mod_eq_of_lt (show c<q by omega)] using ev)
      rw [wrong s r g hne]
  rw [distribution,toReal_uniformOfFintype_bind_apply,Fintype.expect_eq_sum_div_card,Fintype.card_fin]
  have term (j : Fin (n+1)) :
      (((uniformOfFintype Bool).bind fun b =>
        ((samples s r (2*j.val+b.toNat)).bind D).map (decode b)) (parity s r)).toReal =
      1/2 + if j=k then (x-y)/2 else 0 := by
    rw [toReal_uniformOfFintype_bind_apply,Fintype.expect_eq_sum_div_card,Fintype.card_bool,Fintype.sum_bool]
    simp only [decode_mass,Bool.toNat_true,Bool.toNat_false,Nat.add_zero]
    have hj := j.isLt
    rw [val _ (by omega),val _ (by omega)]
    change _ = _
    by_cases he : j=k
    · have eq : j.val=c/2 := congrArg Fin.val he
      rw [if_pos he]
      by_cases hb : c%2=1
      · have H : 2*j.val+1=c := by omega
        have N : 2*j.val≠c := by omega
        rw [if_pos H,if_neg N]
        simp [parity,show count s r=c from rfl,hb]; ring
      · have N : 2*j.val+1≠c := by omega
        have H : 2*j.val=c := by omega
        rw [if_pos H,if_neg N]
        simp [parity,show count s r=c from rfl,hb]; ring
    · have ne : j.val≠c/2 := fun e => he (Fin.ext e)
      have hn : 2*j.val+1≠c := by omega
      have hn' : 2*j.val≠c := by omega
      cases parity s r <;> simp [he,hn,hn'] <;> ring
  simp_rw [term]
  change _ = 1/2 + (x-y)/(2*((n:ℝ)+1))
  simp [Finset.sum_add_distrib]
  field_simp
  <;> ring

end Foundations.SubsetSumProjection
