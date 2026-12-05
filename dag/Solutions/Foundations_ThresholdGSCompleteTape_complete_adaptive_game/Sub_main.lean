import Definitions.Def_Foundations_ThresholdGSCompleteTape

open Foundations
open Foundations.ThresholdGSCompleteTape
open SigabaNeo SigabaNeo.Tape.Prog Turing Cslib Probability Cslib.Probability.PMF SigabaNeo.Lattices.Algo
open Cslib.Crypto.Protocols.SecretSharing ThresholdElGamalFull RSAHashStages RSAHashWires ShamirRoot
open ThresholdGSInternalSetup PrimeShamirTapeSchemes
open scoped ENNReal
variable {q N m P : ℕ} [Fact q.Prime] [NeZero P]
variable (H : Subgroup (ZMod P)ˣ) (p : Shamir.Params (ZMod q) (Fin N)) (L : Finset (Fin N)) (num : Fin m ≃ L)
open Foundations.ThresholdGSCompleteTape

theorem solution {τ : Type} (w b t h : ℕ) (hw : P<2^w) (hn : 1<P) (hb : 2*q≤2^b)
    (order : ∀ v : H,v^q=1) (g pk : H) (hL : L.card=p.threshold) (a : ZMod q)
    (E : W → StateT τ PMF W) (D : W → StateT τ PMF (H × Option H)) (A : Machine 2) (s : τ)
    (bounded : ∀ c st v,v∈(E c st).support → v.1.length≤h) :
    CloseTo ((machine p L num w b t h g.val A).runWith (ThresholdGSOracleTape.host H E D
      (ThresholdGSOracleTape.reply H w)) (encodeTuple [ThresholdRSAUnitTape.word w pk.val]) s)
      ((uniformOfFintype (Shamir.Randomness p)).bind fun r =>
        let ys := fun j : L => Shamir.share p r a j
        A.runWith (ThresholdGSOracleTape.host H E D (fun v u => ThresholdGSVectorGame.serialize H w
          (fun i => u.map fun z => publicShares p L v z ys i))) (initial p L num w b g.val pk.val ys) s)
      (p.threshold*((q:ℝ≥0∞)/2^t)) := by
  apply Foundations.ThresholdGSCompleteTape.game (w:=w) (b:=b) (t:=t) (h:=h) (hw:=hw) (hn:=hn) (hb:=hb) (order:=order) (g:=g) (pk:=pk) (hL:=hL) (a:=a) (E:=E) (D:=D) (A:=A) (s:=s) (bounded:=bounded) <;> assumption
