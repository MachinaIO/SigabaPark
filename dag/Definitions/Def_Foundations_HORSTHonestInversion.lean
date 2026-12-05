import Definitions.Def_Foundations_HORSTFreshGain
/-! # Honest fresh-coordinate probability bounded by the raw HORST inverter
The honest experiment retains only forgeries at an unopened coordinate that
provide a preimage of that leaf. Averaging over the independent external
challenge gives the actual inverter's success probability. -/
namespace Foundations.HORSTHonestInversion
open SigabaNeo Cslib Turing MerkleTree GeneralLamport.Native
open HORSTHonestCoupling HORSTPlantedDriver HORSTPlantedTranscript HORSTPlantedLayout
open HORSTRawInversion (flag good)
abbrev W := List Bool
attribute [local irreducible] Machine.run HORSTPlantedDriver.inverter
set_option maxHeartbeats 45000 in
theorem advantage (a : Config) (j : Position.Idx a) (q : Params) (B L k b : ℕ) (src key : W) (H E Ask Forge : Machine)
    (depth : a.ids.length=2^q.depth) (bits : a.p.outLen=q.digestLen) (item : a.p.outLen=q.itemLen)
    (ht : 0<q.digestLen) (f : W → W) (hf : ∀ z : W,z.length=2*q.digestLen → (f z).length=q.digestLen)
    (call : ∀ z : W,z.length=2*q.digestLen → H.run (encodeTuple [src,key,z])=PMF.pure (MultiTapeTM.frame (f z)))
    (P : W → Finset (Fin (HORSTManyPaths.n q))) (enc : ∀ m,E.run m=PMF.pure (mask (P m)))
    (time : Ask.time≤B) (budget : max (max q.digestLen key.length) (RedTable.width a)≤B)
    :
    let event := fun y raw=>flag (good q L (slotIndex a q depth j) P a.f y raw)
    ((Probability.PMF.uniformOfFintype (Hybrid.Table a)).bind
      (honest a q j f (fun m=>mask (P m)) Ask Forge event)) true ≤
    ((Probability.PMF.uniformOfFintype (Hybrid.Bits a)).bind fun x=>
      let y:=a.f (PRF.funWord x)
      (((inverter a j q B L k b src key H E Ask Forge).run y).map fun z=>flag (a.f z=y))) true := by
  intro event
  apply HORSTFreshGain.average a q j f (fun m=>mask (P m)) Ask Forge event
  intro x
  let y:=a.f (PRF.funWord x)
  have last:=HORSTRawInversion.advantage a j q B L k b src key H E Ask Forge depth bits item ht f hf call P enc time budget y
    (a.images _ (PRF.funWord_length x))
  exact last
end Foundations.HORSTHonestInversion
