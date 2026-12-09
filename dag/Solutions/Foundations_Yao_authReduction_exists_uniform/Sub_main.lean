import Definitions.Def_Foundations_Yao_AuthRedMachineCost

open SigabaNeo Foundations

theorem solution :
    ∃ C e : ℕ, 1 ≤ e ∧ ∀ (p : Garbling.Params) (k κ ι : ℕ)
      (g : Impl PRF.sig) (F : List Bool → List Bool → List Bool),
      Yao.PRFComputes (Yao.prfParams k κ ι) g F →
      ∀ (A : Machine 1) (j : Fin (Yao.nW p)), ∃ B : Machine 1,
        Yao.AuthReductionLaw p ι κ F k A B j ∧
        B.cost ≤ C * (p.secBits + p.inputs + p.gates + p.outputs + k + κ + ι + 1)^e *
          (PRF.cost g)^e * A.cost^e := by
  obtain ⟨K,d,h⟩ := Yao.AuthRedMachineCost.total
  refine ⟨K*3^d,d+1,by omega,?_⟩
  intro p k κ ι G F hc A j
  let M := G.machine PRF.Alg.eval
  let a : Yao.AuthRedBounds.Args := ⟨⟨p,k,κ,ι,j,false,0⟩,M,A⟩
  refine ⟨Yao.AuthRedMachine.machine p k κ ι j M A,Yao.AuthRedMachine.law hc A j,(h a).trans ?_⟩
  let n := p.secBits+p.inputs+p.gates+p.outputs+k+κ+ι+1
  let z := n*PRF.cost G*A.cost
  have hn : 1 ≤ n := by unfold n;omega
  have hg : 1 ≤ PRF.cost G := Machine.one_le_cost M
  have ha := Machine.one_le_cost A
  have h₁ : n ≤ z := (Nat.le_mul_of_pos_right _ hg).trans (Nat.le_mul_of_pos_right _ ha)
  have h₂ : PRF.cost G ≤ z := (Nat.le_mul_of_pos_left _ hn).trans (Nat.le_mul_of_pos_right _ ha)
  have h₃ : A.cost ≤ z := Nat.le_mul_of_pos_left _ (Nat.mul_pos hn hg)
  have hs : Yao.AuthRedOrdinaryCost.size a+1 ≤ 3*z := by
    change p.secBits+p.inputs+p.gates+p.outputs+k+κ+ι+0+M.cost+A.cost+1 ≤ _
    change M.cost ≤ z at h₂
    unfold n at h₁;omega
  have h₄ := Nat.mul_le_mul_left K (Nat.pow_le_pow_left hs d)
  have h₅ := Nat.mul_le_mul_left (K*3^d) (Nat.pow_le_pow_right (hn.trans h₁) (Nat.le_succ d))
  rw [Nat.mul_pow,← Nat.mul_assoc] at h₄
  simpa only [z,n,Nat.mul_pow,Nat.mul_assoc] using h₄.trans h₅
