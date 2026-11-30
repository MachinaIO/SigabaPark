import Definitions.Def_Foundations_ThresholdGSOracleTape

open Foundations
open Foundations.ThresholdGSOracleTape
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Turing
open ElGamalM GGMHM GlueP RSAHashWires RSAHashStages ShamirRoot
open ThresholdElGamalFull Cslib.Crypto.Protocols.SecretSharing ThresholdGSFlatRelay
variable {q N m P : ℕ} [Fact q.Prime] [NeZero P]
variable (H : Subgroup (ZMod P)ˣ) (p : Shamir.Params (ZMod q) (Fin N)) (L : Finset (Fin N)) (num : Fin m ≃ L)
variable {τ : Type}
open Foundations.ThresholdGSOracleTape

theorem solution (w b h : ℕ) (ys : L → ZMod q) (hw : P<2^w) (hn : 1<P) (hb : 2*q≤2^b)
    (order : ∀ v : H,v^q=1) (E : W → StateT τ PMF W) (D : W → StateT τ PMF (H × Option H))
    (bound : ∀ u s r,r∈(E u s).support → r.1.length≤h) (A : Machine 2) (x : W) (s : τ) :
    (reduction (P:=P) p L num w b h ys A).runWith (host H E D (reply H w)) x s =
      A.runWith (host H E D (fun v u => ThresholdGSVectorGame.serialize H w (fun i => u.map fun z =>
        publicShares p L v z ys i))) x s := by
  apply Foundations.ThresholdGSOracleTape.execution (w:=w) (b:=b) (h:=h) (ys:=ys) (hw:=hw) (hn:=hn) (hb:=hb) (order:=order) (E:=E) (D:=D) (bound:=bound) (A:=A) (x:=x) (s:=s) <;> assumption
