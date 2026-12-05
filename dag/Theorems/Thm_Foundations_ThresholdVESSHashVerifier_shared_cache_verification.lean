import Definitions.Def_Foundations_ThresholdVESSHashVerifier

open Foundations Foundations.ThresholdVESSHashVerifier
open SigabaNeo SigabaNeo.Lattices.Algo Cslib Turing Cascade.PacketChain Cascade.PacketRoute ShamirRoot
open ThresholdVESSBitPlan ThresholdVESSSimLaw
open ThresholdGSProofStore (stateWord tableWord packed)
open ThresholdVESSHashRoutes
open ThresholdVESSSaltedROM (challenge)
variable {q P N k d : ℕ} [Fact q.Prime] [NeZero P]
variable (H : Subgroup (ZMod P)ˣ) [Module (ZMod q) (Additive H)] (g : Additive H)
variable (pk : Fin N → Additive H) (x : Fin N → ZMod q) (B : Board (Additive H) N k d)

/-- For canonical fixed-width proofs the clocked verifier implements the public salted random-oracle decision and returns the full updated encoded state, including the lookup table and query logs. -/
theorem Foundations.ThresholdVESSHashVerifier.shared_cache_verification (w b n D m t : ℕ) (h : ROM.Params) (hw : 2*P≤2^w) (hn : 1<P) (hb : 2*q≤2^b)
    (bits : 2^h.outLen≤q) (wide : h.outLen≤b) (st : ROM.State) (sized : ROMHashImpl.Sized h st)
    (a s u v salt : ROM.Word) (hsalt : salt.length=n)
    (shape : [a,s,u,v].map List.length=ThresholdVESSBoardCheck.frameSizes N d w b)
    (hm : st.table.length≤m) (ht : (tableWord st.table).length≤t) (he : h.outLen≤t)
    (hx : (ThresholdVESSProgrammedProof.addr (ThresholdVESSSaltedROM.statement H g pk x w b B) a salt).length≤t)
    (valid : (ThresholdVESSProgrammedProof.addr (ThresholdVESSSaltedROM.statement H g pk x w b B) a salt).length≤h.maxInput)
    (fits : (encodeTuple [boardTail H g pk B w,a,s,u,v,salt,stateWord st]).length≤D) :
    let raw := encodeTuple [a,s,u,v]
    let proof := ThresholdVESSProgrammedProof.reply salt raw
    (machine P k d w b D m t h.outLen x).run (encodeTuple [boardTail H g pk B w,a,s,u,v,salt,stateWord st])=
      (ThresholdVESSPublicVerify.run H g pk x B w b n h proof st).map (fun z => encodeTuple [[z.1],stateWord z.2]) := by
  sorry
