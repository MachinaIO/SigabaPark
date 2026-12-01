import Definitions.Def_Foundations_FSBatchStopCapacity

open Foundations
open SigabaNeo Cslib ROM FiatShamirROMParallelCCA FSCCASaved FSCCABatchResume FSCCAPublicFinish
open Foundations.FSBatchStopCapacity

theorem solution (h : ROM.Params) (p : PKE.Params) (I : ROMPKE.Implementation) (b : Bool) (f : Word → Word → Word → List Word → Option Word) (A : Machine 3) (n : ℕ)
    (x : Prefix A) (hx : x∈(FSCCAPublicFinish.draw h p I b f A n).support)
    (xs : List Word) (s : Session) (k : Word → Prog Word) (eq : x.2.1.1=Sum.inr (xs,s,k))
    (q c : Word) (hit : s.oracle.table.lookup q=some c)
    (key : ∀ y∈(ROMPKE.keyGen h p I empty).support,y.1=x.1 → y.2.table.lookup q≠some c)
    (enc : ∀ fr∈x.2.1.2,¬ FSBatchCoordinateOrigin.privateAt h p I b x.1.1 q c fr) :
    ∃ (i : Fin A.time) (fr : FSElGamalPublicBatch.Fr),
      FSElGamalPublicBatch.eligible h x.2.1.2[i.val]?=some fr ∧ fr.1.1.2=q ∧ fr.2=c := by
  apply FSBatchStopCapacity.public_origin <;> assumption
