import Definitions.Def_Foundations_ThresholdGSFlatSession

open Foundations
open Foundations.ThresholdGSFlatSession
open SigabaNeo Cslib SigabaNeo.Lattices.Algo Cslib.Crypto.Protocols.SecretSharing
open ThresholdElGamalFull RSAHashWires RSAHashStages ShamirRoot ThresholdGSResponsePort ThresholdGSReduction
open ThresholdGSVectorGame (serialize WAdv project)
variable {q N m P : ℕ} [Fact q.Prime] [NeZero P]
variable (H : Subgroup (ZMod P)ˣ) (p : Shamir.Params (ZMod q) (Fin N)) (L : Finset (Fin N)) (num : Fin m ≃ L)
variable {M C D K : Type} [DecidableEq D]
open Foundations.ThresholdGSFlatSession

theorem solution (w b B : ℕ) (cert : (ThresholdGSFlatVector.machine p L num w b).cost≤B)
    (hw : P<2^w) (hn : 1<P) (hb : 2*q≤2^b) (order : ∀ v : H,v^q=1) (hL : L.card=p.threshold)
    (c : ThresholdElGamalFull.Cipher H M C K) (tag : H → D → H) (g : H) (A : WAdv (q:=q) H L M C D) (bit : Bool) :
    let val := validTag (q:=q) g tag
    ((Probability.PMF.uniformOfFintype (ZMod q)).bind fun a =>
      (Probability.PMF.uniformOfFintype (Shamir.Randomness p)).bind fun r =>
        let pk := power g a
        let ys := fun j : L => Shamir.share p r 0 j
        ProbOracleComp.runWith (oracle H p L num w b B cert ys
          (ThresholdGSReduction.oracle (q:=q) c tag val g pk bit none (fun v => some (power v a))))
          (A pk (publicShares p L g pk ys) ys) ∅) =
      threshold p L c tag val g (fun pk vk ys => ProbOracleComp.simulate (project H w) (A pk vk ys)) bit := by
  apply Foundations.ThresholdGSFlatSession.adaptive (w:=w) (b:=b) (B:=B) (cert:=cert) (hw:=hw) (hn:=hn) (hb:=hb) (order:=order) (hL:=hL) (c:=c) (tag:=tag) (g:=g) (A:=A) (bit:=bit) <;> assumption
