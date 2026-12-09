import Definitions.Def_Foundations_RepresentationLog

open SigabaNeo SigabaNeo.Tape.Prog Foundations Foundations.CurveField Foundations.RepresentationLog

theorem Foundations.RepresentationLog.extract {G : Type*} [Group G] (q : ℕ) (hq : q.Prime) (g : G) (hg : orderOf g=q)
    (γ a b c d : ℕ) (hγ : γ<q) (ha : a<q) (hb : b<q) (hc : c<q) (hd : d<q)
    (hneq : (a,b)≠(c,d)) (heq : g^a*(g^γ)^b=g^c*(g^γ)^d) :
    (extractor q).M.cost≤bound q ∧
    (extractor q).M.run (encodeTuple (fields q [a,b,c,d]))=PMF.pure (word q γ) := by
  sorry
