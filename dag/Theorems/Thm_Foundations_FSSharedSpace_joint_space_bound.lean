import Definitions.Def_Foundations_FSSharedSpace

open Foundations
open SigabaNeo Cslib ROM SigmaProtocol FiatShamirROMProgramming FSSharedRoutes
open Foundations.FSSharedSpace

theorem Foundations.FSSharedSpace.joint_space_bound  {R : Relation} (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig)
    (h : ROM.Params) (T n : ℕ) (pw : (SigmaProtocol.paramsWord R p).length≤n)
    (hh : p.chalLen≤n) (wh : h.outLen≤n) (q : Query) (s : ROM.State) (i : ℕ) (hq : q.2.length≤T)
    (size : ∀ x y,request R q.2=some (x,y) → (R.encY y).length≤n)
    (ok : Good (stride T n (FSMixedWidthProof.sample (I.machine Alg.simulate) n p.chalLen).time) i s)
    (r : Word × ROM.State) (hr : r∈(handler R p I h true q s).support) :
    Good (stride T n (FSMixedWidthProof.sample (I.machine Alg.simulate) n p.chalLen).time) (i+1) r.2 := by
  sorry
