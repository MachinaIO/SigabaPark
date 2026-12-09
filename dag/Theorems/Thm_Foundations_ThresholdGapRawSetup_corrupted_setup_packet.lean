import Definitions.Def_Foundations_ThresholdGapRawSetup

open Foundations
open Foundations.ThresholdGapRawSetup
open SigabaNeo Cslib Threshold ThresholdGapGames ThresholdGapRawServer
open GenericThresholdSig (Key)
open ThresholdGapPKEKeys (view sec pub)
variable (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig) (E : Impl PKE.sig)
open Foundations.ThresholdGapRawSetup

theorem Foundations.ThresholdGapRawSetup.corrupted_setup_packet (L : Finset (Fin p.n)) (ks : List Key) (hl : ks.length=p.n) :
    reply p L (view p L ks)=encodeTuple [(GenericThresholdDec.pack ks).1,(GenericThresholdDec.pack ks).2.1,
      encodeTuple (sharesAt p.n (GenericThresholdDec.pack ks).2.2 (L.map (index p.n)))] := by
  sorry
