import Definitions.Def_Foundations_OAEPChecksumDecryptionLaw

namespace Foundations.OAEPChecksumDecryptionLaw
open SigabaNeo Cslib ROM OAEPPlusROM OAEPCheckCommands OAEPChecksumClient OAEPChecksumSearch


theorem _root_.solution (sa : Bool) (w : Widths) (G H T F I : Word → Word)
    (ht : ∀ k,(T k).length=w.tag) (inv : ∀ x : Word,x.length=w.msg+w.tag+w.seed → I (F x)=x)
    (issued : OAEPPlantedReplay.Issued) (ok : ∀ rm∈issued,rm.1.length=w.seed ∧ rm.2.length=w.msg)
    (log : List Word) (y : Word) (k : K w)
    (fresh : y∉OAEPPlantedReplay.images sa G H T F issued)
    (covers : ∀ r m : Word,r.length=w.seed → m.length=w.msg →
      lookup w k (key sa r m) =
        (if key sa r m∈OAEPPlantedReplay.checks sa issued++log then
          some (T (if sa then m++r else r++m)) else none)) :
    let seen := OAEPPlantedReplay.images sa G H T F issued
    eval (FOFalsePositive.lazy (coins w) (commit w) (fun c : Claim w => c.map Prod.fst) none) k
      (dec sa w G H F I y seen) = PMF.pure (PKE.encResult (search sa w G H T F log y),seen,k) := by
  exact public_dec sa w G H T F I ht inv issued ok log y k fresh covers

end Foundations.OAEPChecksumDecryptionLaw
