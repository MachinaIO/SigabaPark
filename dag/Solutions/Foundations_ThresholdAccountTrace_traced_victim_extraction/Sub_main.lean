import Definitions.Def_Foundations_ThresholdAccountTrace

open Foundations
open Foundations.ThresholdAccountTrace
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing MultiTapeTM ElGamalM GlueP GGMHM Threshold
open GenericThresholdSig (Word ok valid bad signature)
open GenericThresholdSig.SecurityTrace (rows extract rows_valid)
open Foundations.ThresholdAccountTrace

theorem solution (p : ThresholdSig.Params) (b : Signature.Params) (S : Impl Signature.sig)
    (B C j : ℕ) (pk m z : Word) (hp : pk.length≤C) (hm : m.length≤C) (hz : z.length≤C)
    (validSig : valid b S p.n p.t B pk m z) (J : Finset ℕ)
    (tr : some J∈(ThresholdSigVariants.traced (machine C) pk m z).support) (hj : j∈J) :
    ∃ v,extract p.n p.t B j z=some v ∧ ok b S (share p.n pk j) m v := by
  apply Foundations.ThresholdAccountTrace.victim (p:=p) (b:=b) (S:=S) (B:=B) (C:=C) (j:=j) (pk:=pk) (m:=m) (z:=z) (hp:=hp) (hm:=hm) (hz:=hz) (validSig:=validSig) (J:=J) (tr:=tr) (hj:=hj) <;> assumption
