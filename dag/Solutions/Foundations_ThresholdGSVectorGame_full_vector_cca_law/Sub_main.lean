import Definitions.Def_Foundations_ThresholdGSVectorGame

open Foundations
open Foundations.ThresholdGSVectorGame
open SigabaNeo Cslib Cslib.Crypto.Protocols.SecretSharing ThresholdElGamalFull ThresholdGSReduction
open ThresholdGSResponsePort (port input)
variable {q N m P : ℕ} [Fact q.Prime] [NeZero P]
variable (H : Subgroup (ZMod P)ˣ) (p : Shamir.Params (ZMod q) (Fin N)) (L : Finset (Fin N)) (num : Fin m ≃ L)
variable {M C D K : Type} [DecidableEq D]
open Foundations.ThresholdGSVectorGame

theorem solution (w b : ℕ) (hw : P<2^w) (hn : 1<P) (hb : 2*q≤2^b)
    (order : ∀ v : H,v^q=1) (hL : L.card=p.threshold)
    (c : ThresholdElGamalFull.Cipher H M C K) (tag : H → D → H) (g : H) (A : WAdv (q:=q) H L M C D) (bit : Bool) :
    let val := validTag (q:=q) g tag
    let hosted := fun (pk : H) (ys : L → ZMod q) (a : ZMod q) =>
      compiled H p L num w b ys (oracle (q:=q) c tag val g pk bit none (fun v => some (power v a)))
    ((Probability.PMF.uniformOfFintype (ZMod q)).bind fun a =>
      (Probability.PMF.uniformOfFintype (Shamir.Randomness p)).bind fun r =>
        let pk := power g a
        let ys := fun j : L => Shamir.share p r 0 j
        ProbOracleComp.runWith (hosted pk ys a) (A pk (publicShares p L g pk ys) ys) ∅) =
      threshold p L c tag val g (fun pk vk ys => ProbOracleComp.simulate (project H w) (A pk vk ys)) bit := by
  apply Foundations.ThresholdGSVectorGame.adaptive (w:=w) (b:=b) (hw:=hw) (hn:=hn) (hb:=hb) (order:=order) (hL:=hL) (c:=c) (tag:=tag) (g:=g) (A:=A) (bit:=bit) <;> assumption
