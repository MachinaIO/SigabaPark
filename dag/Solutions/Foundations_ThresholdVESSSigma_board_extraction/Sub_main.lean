import Definitions.Def_Foundations_ThresholdVESSSigma

open Foundations
open Foundations.ThresholdVESSSigma
open Cslib.Probability.PMF SigmaCompose ElGamalStatementSigma ThresholdVESSBitPlan
variable {q N k d : ℕ} [Fact q.Prime] {G : Type} [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G] [Fintype G]
variable (g : G) (pk : Fin N → G) (x : Fin N → ZMod q) (T : Board G N k d)
open Foundations.ThresholdVESSSigma

theorem solution (c e : ZMod q) (hc : c≠e) (v w : Transcript G q N d)
    (bitsAgree : ∀ j,(v.1 j).1=(w.1 j).1) (linksAgree : ∀ i,(v.2 i).1=(w.2 i).1)
    (hv : accepts g pk x T c v) (hw : accepts g pk x T e w) (hg : g≠0)
    (i : Fin N) (sk : ZMod q) (key : pk i=sk • g) :
    readBits g T sk i • g=expected T.commitment (x i) := by
  apply Foundations.ThresholdVESSSigma.consistency (c:=c) (e:=e) (hc:=hc) (v:=v) (w:=w) (bitsAgree:=bitsAgree) (linksAgree:=linksAgree) (hv:=hv) (hw:=hw) (hg:=hg) (i:=i) (sk:=sk) (key:=key) <;> assumption
