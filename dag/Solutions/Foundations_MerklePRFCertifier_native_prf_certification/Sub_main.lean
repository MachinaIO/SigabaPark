import Definitions.Def_Foundations_MerklePRFCertifier

open Foundations Foundations.MerklePRFCertifier SigabaNeo

theorem solution (w d l m L : ℕ) (root msg p : W) (coins : List W)
    (hm : msg.length=m) (hp : p.length=d*w) (len : coins.length=d-1) (fit : ∀ c∈coins,c.length=l)
    (D S Q : Machine) (F : W → W) (gen : ∀ c∈coins,D.run c=PMF.pure (F c))
    (kw : ∀ c∈coins,(F c).length=root.length) :
    let nodes:=coins.map F
    let path:=splitPath w d p
    (certifier w d l m L root D S Q).run (encodeTuple [encodeTuple coins,msg,p])=
      ((RevocationTree.Batch.allCalls S (MerkleCertificateBatch.calls L msg root path nodes)).bind
        fun sigs => Q.run (encodeTuple (nodes.map (List.take L)++sigs))).map
        (fun sig => encodeTuple [sig,p]) := by
  exact Foundations.MerklePRFCertifier.execute w d l m L root msg p coins hm hp len fit D S Q F gen kw
