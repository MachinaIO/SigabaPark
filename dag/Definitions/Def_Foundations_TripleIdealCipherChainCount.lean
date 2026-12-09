import Definitions.Def_Foundations_TripleIdealCipherChains
import Definitions.Def_Foundations_PermutationDomains_Comparison

namespace Foundations.TripleIdealCipher
open PermutationDomains
variable {K X : Type} [Fintype K] [DecidableEq K] [Nonempty K] [Fintype X] [DecidableEq X] [Nonempty X]

private noncomputable def ix {d : ℕ} (s : Subkeys K d) : (↥s.val) ≃ Fin d :=
  Finset.equivFinOfCardEq (Finset.mem_powersetCard.mp s.property).2

private noncomputable def plant {d : ℕ} (s : Subkeys K d) (y : X) (w : Fin d → X)
    (p : Tables K X) : Tables K X := fun j =>
  if h : j ∈ s.val then (p j).trans (Equiv.swap y (w (ix s ⟨j,h⟩))) else p j

private theorem plant_inv {d : ℕ} (s : Subkeys K d) (x y : X) (w : Fin d → X) (p : Tables K X)
    (hp : ∀ j∈s.val, p j x = y) :
    let p' := plant s y w p
    let w' := fun i => p' ((ix s).symm i).val x
    (plant s y w' p',w') = (p,w) := by
  dsimp only
  have hw : (fun i => plant s y w p ((ix s).symm i).val x) = w := by
    funext i
    simp [plant,((ix s).symm i).property,hp]
  rw [hw]
  congr 1
  funext j
  by_cases hj : j ∈ s.val <;> ext z <;> simp [plant,hj]

private theorem crowd_count (d : ℕ) :
    Nat.card {p : Tables K X // crowded d p} * Fintype.card X ^ d ≤
      Fintype.card X ^ 2 * (Fintype.card K).choose d * Nat.card (Tables K X) := by
  classical
  let B := {p : Tables K X // crowded d p}
  choose x y s h using (fun p : B => p.property)
  let enc (v : B × (Fin d → X)) :=
    (x v.1,y v.1,s v.1,plant (s v.1) (y v.1) v.2 v.1.val)
  let dec (v : X × X × Subkeys K d × Tables K X) :=
    let (a,b,S,p) := v
    let w := fun i => p ((ix S).symm i).val a
    (plant S b w p,w)
  have recover (v : B × (Fin d → X)) : dec (enc v) = (v.1.val,v.2) :=
    plant_inv _ _ _ _ _ (h v.1)
  have inj : Function.Injective enc := by
    intro a b he
    have hh := congrArg dec he
    rw [recover,recover] at hh
    exact Prod.ext (Subtype.ext (congrArg Prod.fst hh))
      (congrArg (fun z : Tables K X × (Fin d → X) => z.2) hh)
  have H := Nat.card_le_card_of_injective enc inj
  simpa [B,Subkeys,Nat.card_eq_fintype_card,Fintype.card_prod,Finset.card_powersetCard,pow_two,mul_assoc] using H

private theorem chain_count (p : Tables K X) (t : List (Entry K X)) (d : ℕ)
    (h : ¬crowded d p) (hv : ∀ k x y, (k,x,y) ∈ t → p k x = y) :
    Nat.card {ks : Keys K // joined ks t} ≤ t.length^2*d := by
  classical
  let B := {ks : Keys K // joined ks t}
  have pair (v : B) : ∃ (i j : Fin t.length),
      (t.get i).1=v.val.1 ∧ (t.get j).1=v.val.2.2 ∧ p v.val.2.1 (t.get i).2.2 = (t.get j).2.1 := by
    obtain ⟨a,b,c,l,h₁,h₂,h₃⟩ := v.property
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp h₁
    obtain ⟨j,hj⟩ := List.mem_iff_get.mp h₃
    exact ⟨i,j,by rw [hi],by rw [hj],by rw [hi,hj];exact hv _ _ _ h₂⟩
  choose i j hi hj hp using pair
  let fib (z : Fin t.length × Fin t.length) := {k : K // p k (t.get z.1).2.2 = (t.get z.2).2.1}
  let enc (v : B) : (z : Fin t.length × Fin t.length) × fib z :=
    ⟨(i v,j v),⟨v.val.2.1,hp v⟩⟩
  let dec (z : (idx : Fin t.length × Fin t.length) × fib idx) : Keys K :=
    ((t.get z.1.1).1,z.2.val,(t.get z.1.2).1)
  have recov (v : B) : dec (enc v) = v.val := by dsimp only [dec,enc];rw [hi,hj]
  have inj : Function.Injective enc := fun _ _ he => Subtype.ext (by simpa only [recov] using congrArg dec he)
  have cap (z : Fin t.length × Fin t.length) : Fintype.card (fib z) ≤ d := by
    let s := Finset.univ.filter (fun k : K => p k (t.get z.1).2.2 = (t.get z.2).2.1)
    have hh : Fintype.card (fib z) = s.card := Fintype.card_subtype _
    rw [hh]
    by_contra! hn
    obtain ⟨r,hr⟩ := (Finset.powersetCard_nonempty.mpr hn.le : (s.powersetCard d).Nonempty)
    have hr' := Finset.mem_powersetCard.mp hr
    apply h
    exact ⟨_,_,⟨r,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hr'.2⟩⟩,fun k hk =>
      (Finset.mem_filter.mp (hr'.1 hk)).2⟩
  have H := Fintype.card_le_of_injective enc inj
  rw [Fintype.card_sigma] at H
  exact (show Nat.card B ≤ _ by simpa [Nat.card_eq_fintype_card] using H).trans
    ((Finset.sum_le_sum fun z _ => cap z).trans_eq (by simp [Fintype.card_prod,pow_two,mul_assoc]))


private noncomputable def ind (P : Prop) : ℝ := by classical exact if P then 1 else 0

theorem bound (ask : Ask K X) (q d : ℕ) :
    chainProbability ask q ≤ ((q^2*d : ℕ) : ℝ)/(Fintype.card K : ℝ)^3 +
      (Fintype.card X : ℝ)^2 * (Fintype.card K).choose d / (Fintype.card X : ℝ)^d := by
  classical
  let A := Tables K X
  let k : ℝ := Fintype.card K
  let n : ℝ := Fintype.card X
  let N : ℝ := Fintype.card A
  let C : ℝ := (Fintype.card K).choose d
  let m : ℝ := ((q^2*d : ℕ) : ℝ)
  have hk : 0 < k := by unfold k;exact_mod_cast (Fintype.card_pos : 0 < Fintype.card K)
  have hn : 0 < n := by unfold n;exact_mod_cast (Fintype.card_pos : 0 < Fintype.card X)
  have hN : 0 < N := by unfold N;exact_mod_cast (Fintype.card_pos : 0 < Fintype.card A)
  have hK : (Fintype.card (Keys K) : ℝ) = k^3 := by simp [Keys,k,Fintype.card_prod];ring
  have cv : chainProbability ask q =
      (∑ p : A, ∑ ks : Keys K, ind (joined ks (log ask p q))) / (N*k^3) := by
    rw [chainProbability,Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
    rw [← Fintype.sum_prod_type (f := fun z : A × Keys K => ind (joined z.2 (log ask z.1 q)))]
    simp only [ind,Finset.sum_boole, Fintype.card_prod,Nat.cast_mul,hK,Set.mem_ofPred_eq,N,A,k]
    ring
  have step (p : A) : (∑ ks : Keys K, ind (joined ks (log ask p q))) ≤ m + ind (crowded d p)*k^3 := by
    by_cases h : crowded d p
    · have ha : ∑ ks : Keys K, ind (joined ks (log ask p q)) ≤ ∑ _ : Keys K, (1:ℝ) :=
        Finset.sum_le_sum fun _ _ => by unfold ind;split <;> norm_num
      have hm : 0 ≤ m := by unfold m;positivity
      simpa only [ind,h,ite_true,one_mul] using ha.trans (show (∑ _ : Keys K,(1:ℝ)) ≤ m+k^3 by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,hK];linarith)
    · have hl : (log ask p q).length ≤ q := by
        have aux (a : ℕ) : (log ask p a).length ≤ a := by
          induction a with
          | zero => rfl
          | succ a ih => cases h : ask (log ask p a) <;> simp [log,h] <;> omega
        exact aux _
      have H := (chain_count p (log ask p q) d h ((replay ask p p q).mp rfl)).trans
        (Nat.mul_le_mul_right d (Nat.pow_le_pow_left hl 2))
      rw [Nat.card_eq_fintype_card,Fintype.card_subtype] at H
      simp only [ind,h,ite_false,zero_mul,add_zero,Finset.sum_boole,m]
      exact_mod_cast H
  have tail : (∑ p : A, ind (crowded d p)) * n^d ≤ n^2*C*N := by
    have H := crowd_count (K := K) (X := X) d
    simp only [Nat.card_eq_fintype_card,Fintype.card_subtype] at H
    simp only [ind,Finset.sum_boole,n,C,N,A]
    exact_mod_cast H
  have su := Finset.sum_le_sum (s := Finset.univ) fun p _ => step p
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.sum_mul] at su
  rw [cv]
  change _ ≤ m/k^3 + n^2*C/n^d
  apply (div_le_iff₀ (mul_pos hN (pow_pos hk 3))).mpr
  apply su.trans
  have hh : (∑ p : A, ind (crowded d p)) ≤ n^2*C*N/n^d := (le_div_iff₀ (pow_pos hn d)).mpr tail
  calc
    _ ≤ N*m + (n^2*C*N/n^d)*k^3 := by gcongr
    _ = _ := by field_simp <;> ring
end Foundations.TripleIdealCipher
