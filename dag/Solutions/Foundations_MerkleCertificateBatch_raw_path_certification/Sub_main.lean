import Definitions.Def_Foundations_MerkleCertificateBatch

open Foundations Foundations.MerkleCertificateBatch SigabaNeo

theorem solution (w m k L : ℕ) (msg root : W) (p : List W) (hm : msg.length=m) (hk : root.length=k)
    (wp : ∀ i∈p,i.length=w) (D S Q : Machine) (F : List W → W)
    (derive : ∀ j,j<p.length-1 → D.run (encodeTuple (p.take (j+1)))=PMF.pure (F (p.take (j+1))))
    (kw : ∀ j,j<p.length-1 → (F (p.take (j+1))).length=k) :
    let ch:=(List.range (p.length-1)).map fun j => F (p.take (j+1))
    (pathMachine w p.length m k L D S Q).run (encodeTuple (msg::root::p))=
      (RevocationTree.Batch.allCalls S (calls L msg root p ch)).bind fun sigs =>
        Q.run (encodeTuple (ch.map (List.take L)++sigs)) := by
  exact Foundations.MerkleCertificateBatch.path w m k L msg root p hm hk wp D S Q F derive kw
