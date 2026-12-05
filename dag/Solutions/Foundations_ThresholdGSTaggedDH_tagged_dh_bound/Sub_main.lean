import Definitions.Def_Foundations_ThresholdGSTaggedDH

open Foundations
open Foundations.ThresholdGSTaggedDH
open Cslib Cslib.Probability.PMF Cslib.Crypto.Protocols.SecretSharing ThresholdElGamalFull ThresholdGSReduction
variable {q N : ℕ} [Fact q.Prime] {G M C K D : Type} [CommGroup G] [Fintype G] [DecidableEq D]
open Foundations.ThresholdGSTaggedDH

theorem solution (p : Shamir.Params (ZMod q) (Fin N)) (L : Finset (Fin N)) (hL : L.card=p.threshold)
    (g : G) (hg : ∀ v : G,v^q=1) (tag : G → D → G) (c : Cipher G M C K) [Fintype K] [Nonempty K]
    (extract : ∀ v : G,(uniformOfFintype G).map (c.derive v)=uniformOfFintype K)
    (payload : ∀ m n : M,(uniformOfFintype K).bind (fun k => ProbComp.eval (c.encrypt k m)) =
      (uniformOfFintype K).bind (fun k => ProbComp.eval (c.encrypt k n)))
    (A : Adv q L G M C D) :
    let R := fun b => ((threshold p L c tag (validTag (q:=q) g tag) g A b).map Prod.fst true).toReal
    let E := fun b r => (experiment (q:=q) g tag (adversary p L g c A b) r true).toReal
    |R false-R true| ≤ |E false false-E false true|+|E true false-E true true| := by
  apply Foundations.ThresholdGSTaggedDH.security (p:=p) (L:=L) (hL:=hL) (g:=g) (hg:=hg) (tag:=tag) (c:=c) (extract:=extract) (payload:=payload) (A:=A) <;> assumption
