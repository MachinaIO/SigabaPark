import Definitions.Def_Foundations_ThresholdBLSExtractRoutes
import Definitions.Def_Foundations_ThresholdBLSExtractLaw

/-! Normalize variable-sized extraction data to the public cap before invoking the physical aggregate correction. -/
namespace Foundations.ThresholdBLSExtractPad
open SigabaNeo Cslib Pairing ThresholdBLSLinear ShamirRoot Cascade.PacketChain
open ThresholdBLSPadMask (padded)
variable (P : Certified.Params) (N : ℕ)
noncomputable def machine (B : ℕ) :=
  carry (ThresholdBLSExtractRoutes.first B) (fun _ => ThresholdBLSPadMask.machine (N*ThresholdBLSExtractTape.w P)) fun L =>
  carry (ThresholdBLSExtractRoutes.second L) (fun _ => ThresholdBLSPadMask.machine N) fun L =>
  chain (ThresholdBLSExtractRoutes.ready L) fun _ => ThresholdBLSExtractTape.machine P N

theorem run (B : ℕ) (known bits hash sig : W) (hb : (encodeTuple [known,bits,hash,sig]).length≤B)
    (hk : known.length≤N*ThresholdBLSExtractTape.w P) (hs : bits.length≤N) :
    (machine P N B).M.run (encodeTuple [known,bits,hash,sig])=(ThresholdBLSExtractTape.machine P N).M.run
      (encodeTuple [padded (N*ThresholdBLSExtractTape.w P) known,padded N bits,hash,sig]) := by
  unfold machine
  apply pure_carry _ _ _ _ known _ [bits,hash,sig] (ThresholdBLSExtractRoutes.first_run _ _ _ _ _ hb)
  · intro _; exact ThresholdBLSPadMask.run _ _ hk
  intro h1
  apply pure_carry _ _ _ _ bits _ [_,hash,sig] (ThresholdBLSExtractRoutes.second_run _ _ _ _ _ h1)
  · intro _; exact ThresholdBLSPadMask.run _ _ hs
  intro h2
  apply pure_chain _ _ _ _ (ThresholdBLSExtractRoutes.ready_run _ _ _ _ _ h2)
  intro _;rfl

end Foundations.ThresholdBLSExtractPad
