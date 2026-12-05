import Definitions.Def_Foundations_ThresholdVESSTotalVerifier

open Foundations Foundations.ThresholdVESSTotalVerifier
open SigabaNeo Cslib Cascade.PacketChain Cascade.PacketRoute ShamirRoot
open ThresholdGSProofStore (stateWord tableWord packed)
open Turing ThresholdVESSBitPlan
open ThresholdVESSHashVerifier (boardTail)
open ThresholdVESSFixedProof (salt raw)
open ThresholdVESSRejectLaw (A S Well candidate)
open ThresholdVESSBoardCheck (baseSize)
open ThresholdVESSMalformedRoutes
open SigabaNeo.Lattices.Algo
variable {q P N k d : ℕ} [Fact q.Prime] [NeZero P]
variable (H : Subgroup (ZMod P)ˣ) [Module (ZMod q) (Additive H)] (g : Additive H)
variable (pk : Fin N → Additive H) (x : Fin N → ZMod q) (B : ThresholdVESSBitPlan.Board (Additive H) N k d)

/-- On arbitrary proof bytes within the packet clock, the verifier produces exactly the public decision and random-oracle state, including for malformed envelopes and oversized requests. -/
theorem Foundations.ThresholdVESSTotalVerifier.arbitrary_proof_verification (w b n D m t : ℕ) (h : ROM.Params) (hw : 2*P≤2^w) (hn : 1<P) (hb : 2*q≤2^b)
    (bits : 2^h.outLen≤q) (wide : h.outLen≤b) (st : ROM.State) (sized : ROMHashImpl.Sized h st)
    (p : List Bool) (hm : st.table.length≤m) (ht : (tableWord st.table).length≤t) (he : h.outLen≤t)
    (hx : (ThresholdVESSPublicVerify.address H g pk x B w b p).length≤t)
    (hi : (encodeTuple [p,boardTail H g pk B w,stateWord st]).length≤D) :
    (machine P k d w b n D m t h x).run (encodeTuple [p,boardTail H g pk B w,stateWord st])=
      (ThresholdVESSPublicVerify.run H g pk x B w b n h p st).map (fun z => encodeTuple [[z.1],stateWord z.2]) := by
  sorry
