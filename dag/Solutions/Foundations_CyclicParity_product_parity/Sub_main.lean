import Definitions.Def_Foundations_CyclicParity

open Foundations SigabaNeo SigabaNeo.Lattices.Algo

theorem solution {G : Type*} [Group G] (g : G) (a b h : ℕ) (bits : List Bool)
    (pos : 0<h) (ord : orderOf g=2*h) (hv : val bits=h) :
    (((CyclicParity.evaluate (g^a) bits).1=1 ∨ (CyclicParity.evaluate (g^b) bits).1=1) ↔ Even ((a*b)%(2*h))) ∧
      (CyclicParity.evaluate (g^a) bits).2+(CyclicParity.evaluate (g^b) bits).2 ≤ 4*bits.length := by
  have ha := CyclicParity.evaluate_spec (g^a) bits
  have hb := CyclicParity.evaluate_spec (g^b) bits
  rw [ha.1,hb.1,hv]
  exact ⟨CyclicParity.product_iff g a b h pos ord,by omega⟩
