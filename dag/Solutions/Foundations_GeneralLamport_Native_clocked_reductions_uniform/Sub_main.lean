import Definitions.Def_Foundations_GeneralLamportRedEnd

open SigabaNeo Foundations Foundations.GeneralLamport.Native

theorem solution :
    ∃ C d : ℕ,∀ (a : Config) (A : Machine 1),
      (Clocked.distinguisher a A).cost≤C*(a.resources.size+1)^d*A.cost ∧
      (∀ j : Position.Idx a,(Clocked.inverter a A j).cost≤C*(a.resources.size+1)^d*A.cost) ∧
      prob (Signature.forgeExp a.q a.impl (some 1) A) (Signature.Wins a.q) ≤
        (∑ j : Position.Idx a,(IterOneWay.iowExp (Lamport.owParams a.level a.p.outLen) a.g
          (Clocked.inverter a A j) true).toReal)+
        |outputsOne (PRF.prfExp a.p (PRF.realFun a.p a.I) (Clocked.distinguisher a A))-
          outputsOne (PRF.prfExp a.p (PRF.idealFun a.p) (Clocked.distinguisher a A))| := by
  obtain ⟨C,d,h⟩ := Clocked.uniform
  refine ⟨C,d,fun a A => ⟨(h a A).1,(h a A).2,?_⟩⟩
  have bound := Clocked.concrete a A
  rw [Ports.prf_gap a A _ (RedDistinguish.table_law a A)] at bound
  exact bound
