import Definitions.Def_Foundations_MerkleInternalKeys

open Foundations Foundations.MerkleInternalKeys SigabaNeo

theorem Foundations.MerkleInternalKeys.raw_prefix_derivation (w m k : ℕ) (msg root : W) (p : List W) (hm : msg.length=m) (hk : root.length=k)
    (hw : ∀ i∈p,i.length=w) (derive finish : Machine) (F : List W → W)
    (hF : ∀ j,j<p.length-1 → derive.run (encodeTuple (p.take (j+1)))=PMF.pure (F (p.take (j+1)))) :
    (machine w p.length m k derive finish).run (encodeTuple (msg::root::p))=
      finish.run (encodeTuple ((msg::root::p)++(List.range (p.length-1)).map (fun j => F (p.take (j+1))))) := by
  sorry
