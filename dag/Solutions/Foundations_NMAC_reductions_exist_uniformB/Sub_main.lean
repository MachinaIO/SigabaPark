import Definitions.Def_Foundations_NMAC_ForwardCost
import Definitions.Def_Foundations_NMAC_CollisionFinder

open SigabaNeo Foundations

theorem solution :
    ∃ c e : ℕ, ∀ (kappa n ell secBits secBits' : ℕ) (fpad : List Bool)
      (f : Impl PRF.sig) (F' : List Bool → List Bool → List Bool),
      kappa + fpad.length = n → 1 ≤ n →
      NMAC.Computes (NMAC.prfP secBits kappa n) f F' →
      PRF.WellFormed (NMAC.prfP secBits kappa n) f →
      ∀ A : Machine 1, ∃ B₁ B₂ : Machine 1,
        NMAC.Red1Law secBits kappa n ell secBits' fpad F' A B₁ ∧
        NMAC.Red2LawB secBits kappa n ell secBits' (Nat.log 2 A.time + 1) A B₂ ∧
        B₁.cost ≤ c * ((secBits + secBits' + kappa + n + ell + 1) * PRF.cost f * A.cost) ^ e ∧
        B₂.cost ≤ c * ((secBits + secBits' + kappa + n + ell + 1) * PRF.cost f * A.cost) ^ e := by
  obtain ⟨C,D,h₁⟩ := NMAC.Forward.Cost.cost
  obtain ⟨K,E,h₂⟩ := NMAC.collision_finder_uniform
  refine ⟨C*4^D+K,D+E,?_⟩
  intro k n m s s' pad f F hp hn hc hw A
  let x : NMAC.Forward.Cost.Args := ⟨s,k,n,m,s',pad,f,A⟩
  let S := s+s'+k+n+m+1
  let X := S*PRF.cost f*A.cost
  have hs : 1 ≤ S := by unfold S; omega
  have hf : 1 ≤ PRF.cost f := (f.machine PRF.Alg.eval).one_le_cost
  have ha := A.one_le_cost
  have hsX : S ≤ X := (Nat.le_mul_of_pos_right S hf).trans (Nat.le_mul_of_pos_right _ ha)
  have hfX : PRF.cost f ≤ X := (Nat.le_mul_of_pos_left _ hs).trans (Nat.le_mul_of_pos_right _ ha)
  have haX : A.cost ≤ X := Nat.le_mul_of_pos_left _ (Nat.mul_pos hs hf)
  have hx : 1 ≤ X := hs.trans hsX
  have hb : NMAC.Forward.Cost.size x+1 ≤ 4*X := by
    change s+s'+k+n+m+pad.length+PRF.cost f+A.cost+1 ≤ _
    unfold S at hsX
    omega
  obtain ⟨B₂,hB,hcost⟩ := h₂ s k n m s' A hn
  refine ⟨NMAC.Forward.Cost.B x,B₂,NMAC.Forward.red1_law s k n m s' pad f F hc hw hp hn A,hB,?_,?_⟩
  · calc (NMAC.Forward.Cost.B x).cost ≤ C*(NMAC.Forward.Cost.size x+1)^D := h₁ x
         _ ≤ C*(4*X)^D := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb D)
         _ = (C*4^D)*X^D := by ring
         _ ≤ (C*4^D+K)*X^(D+E) := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right hx (by omega))
  · have hbase : S*A.cost ≤ X := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right S hf)
    exact hcost.trans (Nat.mul_le_mul (by omega) ((Nat.pow_le_pow_left hbase E).trans
      (Nat.pow_le_pow_right hx (by omega))))
