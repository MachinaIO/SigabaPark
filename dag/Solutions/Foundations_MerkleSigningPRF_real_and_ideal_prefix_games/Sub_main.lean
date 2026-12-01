import Definitions.Def_Foundations_MerkleSigningPRF

open Foundations Foundations.MerkleSigningPRF SigabaNeo Cslib Foundations.MerkleSigningHybrid

theorem solution (g : Config) (A : Machine 1) (p : PRF.Params) (I : Impl PRF.sig) (F : W → W)
    (f : W → W → W) (hin : p.inLen=g.d*g.w+1) (hout : p.outLen=g.l)
    (impl : ∀ k z : W,k.length=p.keyLen → z.length=p.inLen → PRF.eval p I k z=PMF.pure (f k z))
    (wf : PRF.WellFormed p I) (gen : ∀ c : W,c.length=g.l → g.D.run c=PMF.pure (F c))
    (kw : ∀ c : W,c.length=g.l → (F c).length=g.root.length) :
    PRF.prfExp p (PRF.realFun p I) (attacker g A)=
      (uniformWord p.keyLen).bind (fun k => A.runWith (host g (f k) F) (input g) ()) ∧
    PRF.prfExp p (PRF.idealFun p) (attacker g A)=
      (Cslib.Probability.PMF.uniformOfFintype (PRF.Funs p.inLen p.outLen)).bind
        (fun t => A.runWith (host g (fun z => PRF.funWord (t (PRF.wordFun p.inLen z))) F) (input g) ()) := by
  exact Foundations.MerkleSigningPRF.games g A p I F f hin hout impl wf gen kw
