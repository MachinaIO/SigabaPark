import Definitions.Def_Foundations_ThresholdGSHonestGame

open Foundations
open Foundations.ThresholdGSHonestGame
open SigabaNeo Cslib Probability Cslib.Probability.PMF Cslib.Crypto.Protocols.SecretSharing
open ThresholdElGamalFull PrimeShamirTapeSchemes
open scoped ENNReal
variable {q N m P : ℕ} [Fact q.Prime] [NeZero P]
variable (H : Subgroup (ZMod P)ˣ) (p : Shamir.Params (ZMod q) (Fin N)) (L : Finset (Fin N)) (num : Fin m ≃ L)
variable {τ : Type}
open Foundations.ThresholdGSHonestGame

theorem solution (w b t h : ℕ) (hw : P<2^w) (hn : 1<P) (hb : 2*q≤2^b)
    (order : ∀ v : H,v^q=1) (g : H) (hL : L.card=p.threshold)
    (E : H → W → StateT τ PMF W) (D : H → W → StateT τ PMF (H × Bool)) (A : Machine 2) (s : τ)
    (bound : ∀ pk c st v,v∈(E pk c st).support → v.1.length≤h) :
    CloseTo ((uniformOfFintype (ZMod q)).bind fun a =>
      let pk := power g a
      (ThresholdGSCompleteTape.machine p L num w b t h g.val A).runWith
        (ThresholdGSOracleTape.host H (E pk) (decrypt H a (D pk)) (ThresholdGSOracleTape.reply H w))
        (encodeTuple [ThresholdRSAUnitTape.word w pk.val]) s)
      ((uniformOfFintype (ZMod q)).bind fun a => (uniformOfFintype (Shamir.Randomness p)).bind fun r =>
        A.runWith (ideal H p w r a (E (power g a)) (D (power g a))) (view H p L num w b g a r) s)
      (p.threshold*((q:ℝ≥0∞)/2^t)) := by
  apply Foundations.ThresholdGSHonestGame.game (w:=w) (b:=b) (t:=t) (h:=h) (hw:=hw) (hn:=hn) (hb:=hb) (order:=order) (g:=g) (hL:=hL) (E:=E) (D:=D) (A:=A) (s:=s) (bound:=bound) <;> assumption
