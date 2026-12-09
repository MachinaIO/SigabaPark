import Definitions.Def_Foundations_ThresholdRSACPAWord

open Foundations
open Foundations.ThresholdRSACPAWord
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Probability Cslib.Probability.PMF
open ThresholdRSAThree (keys unmask observe)
open ThresholdRSAWordPort (attacker keyFields)
open ThresholdRSAIntervalTape (offsets)
open scoped ENNReal
variable {n : ℕ} [NeZero n]
open Foundations.ThresholdRSACPAWord

theorem solution (A : Machine 2) (rp : RSA.Params) (b e d W B : ℕ) (i : Fin 3)
    (hw : n<2^(2*rp.primeBits)) (hn : 1<n) (he : rp.e≠0) (hk : n^2<2^e) (hW : 2*n^2≤2^W)
    (key : ∀ x : ZMod n,(x^rp.e)^d=x) :
    |real A rp n d e i false-real A rp n d e i true| ≤
      |reduced A rp n b e W B i false-reduced A rp n b e W B i true|+
        2*((d:ℝ)/n^2 + A.time*n/2^b + 2*(n:ℝ)^2/2^B) := by
  apply Foundations.ThresholdRSACPAWord.advantage (A:=A) (rp:=rp) (b:=b) (e:=e) (d:=d) (W:=W) (B:=B) (i:=i) (hw:=hw) (hn:=hn) (he:=he) (hk:=hk) (hW:=hW) (key:=key) <;> assumption
