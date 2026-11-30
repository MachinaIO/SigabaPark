import Definitions.Def_Foundations_CounterCheck

open Foundations SigabaNeo

theorem solution (p : PRF.Params) (I : Impl PRF.sig) (hf : PRF.WellFormed p I) (k g : List Bool) (i : ℕ)
    (hk : k.length=p.keyLen) (hg : g.length=p.outLen) :
    let old := SigabaNeo.Lattices.Algo.toBits p.inLen i ++ k
    let new := SigabaNeo.Lattices.Algo.toBits p.inLen (i+1) ++ k
    (CounterCheck.check p I).run (Turing.MultiTapeTM.frame old ++ g) = (PRF.eval p I k (SigabaNeo.Lattices.Algo.toBits p.inLen i)).map
      (fun z => decide (z=g)::(if z=g then new else old)) := by
  exact CounterCheck.law p I hf k g i hk hg
