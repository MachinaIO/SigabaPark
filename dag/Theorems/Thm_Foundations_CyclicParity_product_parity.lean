import Definitions.Def_Foundations_CyclicParity

open Foundations SigabaNeo SigabaNeo.Lattices.Algo

theorem Foundations.CyclicParity.product_parity {G : Type*} [Group G] (g : G) (a b h : ℕ) (bits : List Bool)
    (pos : 0<h) (ord : orderOf g=2*h) (hv : val bits=h) :
    (((CyclicParity.evaluate (g^a) bits).1=1 ∨ (CyclicParity.evaluate (g^b) bits).1=1) ↔ Even ((a*b)%(2*h))) ∧
      (CyclicParity.evaluate (g^a) bits).2+(CyclicParity.evaluate (g^b) bits).2 ≤ 4*bits.length := by
  sorry
