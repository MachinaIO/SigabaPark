import Definitions.Def_Foundations_ThresholdRSAWordPort

open Foundations
open Foundations.ThresholdRSAWordPort
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Probability Turing
open ThresholdRSAAuxPort RSAHashStages RSAHashWires
open scoped ENNReal
variable {n : ℕ} [NeZero n]
open Foundations.ThresholdRSAWordPort

theorem solution {σ : Type} (A : Machine 2) (R : ℕ) (rp : RSA.Params) (b e : ℕ) (i : Fin 3) (k : ℤ × ℤ)
    (hw : n<2^(2*rp.primeBits)) (hn : 1<n) (he : rp.e≠0) (hk : k.1.natAbs<2^e ∧ k.2.natAbs<2^e)
    (O : Fin 1 × Word → StateT σ PMF Word) (hR : ∀ w s,∀ z∈(O (0,w) s).support,z.1.length≤R) (pk : Word) (s : σ) :
    CloseTo ((attacker A R rp n b e i k).runWith O pk s)
      (A.runWith (oracle O rp i k (Cslib.Probability.PMF.uniformOfFintype (Fin 1 → ZMod n))) pk s)
      (A.time*((n:ℝ≥0∞)/2^b)) := by
  apply Foundations.ThresholdRSAWordPort.adaptive (A:=A) (R:=R) (rp:=rp) (b:=b) (e:=e) (i:=i) (k:=k) (hw:=hw) (hn:=hn) (he:=he) (hk:=hk) (O:=O) (hR:=hR) (pk:=pk) (s:=s) <;> assumption
