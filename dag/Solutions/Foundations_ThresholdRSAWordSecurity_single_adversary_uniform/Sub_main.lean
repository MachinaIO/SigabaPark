import Definitions.Def_Foundations_ThresholdRSAWordSecurity

open Foundations
open Foundations.ThresholdRSAWordSecurity
open SigabaNeo Cslib.Probability.PMF ThresholdRSACPAWord
open ThresholdRSAWordPort (attacker)
open ThresholdRSAIntervalTape (offsets)
variable {n : ℕ} [NeZero n]
open Foundations.ThresholdRSAWordSecurity

theorem solution (A : Machine 2) (rp : RSA.Params) (b e d W B : ℕ) (i : Fin 3)
    (hw : n<2^(2*rp.primeBits)) (hn : 1<n) (he : rp.e≠0) (hk : n^2<2^e) (hW : 2*n^2≤2^W)
    (key : ∀ x : ZMod n,(x^rp.e)^d=x) :
    ∃ z : Fin 2 → ZMod (n^2), let k := offsets z
      (attacker A (cap rp) rp n b e i k).cost≤
        ThresholdRSAWordCost.overhead A.time (cap rp) (ThresholdRSAWordCost.localCost rp b e)*A.cost ∧
      |real A rp n d e i false-real A rp n d e i true|≤
        |((trial A rp n b e i false k) true).toReal-((trial A rp n b e i true k) true).toReal|+
          2*((d:ℝ)/n^2+A.time*n/2^b+2*(n:ℝ)^2/2^B) := by
  apply Foundations.ThresholdRSAWordSecurity.reduction (A:=A) (rp:=rp) (b:=b) (e:=e) (d:=d) (W:=W) (B:=B) (i:=i) (hw:=hw) (hn:=hn) (he:=he) (hk:=hk) (hW:=hW) (key:=key) <;> assumption
