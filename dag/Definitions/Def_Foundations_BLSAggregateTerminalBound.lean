import Definitions.Def_Foundations_BLSAggregateDriverLemmas
namespace Foundations.BLSClosedAggregate
open SigabaNeo Cslib ROM Pairing BLSGroupROM BLSArithmetic BLSRecognition BLSAggregateROM BLSAggregateClient
open BLSAggregateHost (ops read count dict cap packet physical)
variable {I : Type} [Fintype I] [DecidableEq I] (P : Certified.Params) (code : I ↪ Word)
variable (K : Subgroup P) (R : Message code) (T : Transfer P)
theorem postBound (pop : Bool) (Q t L M : ℕ) (A : Machine (ops pop)) (bound : ∀ i,(code i).length≤L)
    (hq : M<P.val.q) (pk : Key P) (a b : Scalar P) (x w : Word) (s : ℕ × BLSAggregatePublic.S (I:=I) P)
    (hx : x.length≤read P) (hw : w.length≤A.time) (hs : BLSAggregateHost.inv P A.time s) (S : Set Word) (reject : []∉S) :
    accepted (BLSAggregateAdaptiveFold.finish P (BLSBoundedReduction.entries P Q t) pop pk T code M w s.2.2) S ≤
    accepted ((stages P code K R T pop Q t L M A).finish.run (encodeTuple [w,BLSAggregateHost.E P code a b pk x Q s])) S := by
  let g := A.time
  let B := packet P Q L g
  let inner := BLSAggregatePublic.enc P code a b pk x Q s.2
  let term := BLSAggregatePost.machine P code K R T pop Q t L (dict g M) (g+1) M B
  have hc := BLSAggregateHost.fits P code Q L g a b pk x s bound hx hs
  have hlen : (BLSAggregateHost.E P code a b pk x Q s).length≤cap P Q L g := hc.2
  have hp : (encodeTuple [w,BLSAggregateHost.E P code a b pk x Q s]).length≤B := by
    simp only [B,packet,PRFMAC.length_two];change w.length≤g at hw;omega
  have eq := BLSAccess.finish_run B term.M w (List.replicate s.1 true) inner hp
  change _ ≤ accepted ((BLSAccess.finish B term.M).M.run _) S
  rw [show BLSAggregateHost.E P code a b pk x Q s = encodeTuple [List.replicate s.1 true,inner] from rfl,eq]
  cases hraw : parsed P code pop M w with
  | none =>
    have e : BLSAggregateAdaptiveFold.finish P (BLSBoundedReduction.entries P Q t) pop pk T code M w s.2.2 = PMF.pure [] := by simp only [BLSAggregateAdaptiveFold.finish,hraw]
    rw [e]
    simp [accepted,reject,PMF.pure_apply]
  | some z =>
    obtain ⟨ss,sig⟩ := z
    have ht : s.2.2.length+3*M≤dict g M := Nat.add_le_add_right ((Nat.le_add_left _ (2*s.1)).trans hs.2) _
    have hi : inner.length≤BLSAggregateHost.inner P Q L g := hc.1
    have H : BLSAggregateHost.inner P Q L g≤cap P Q L g := by unfold cap;omega
    have store : (encodeTuple [w,inner]).length≤B := by
      change w.length≤g at hw
      simp only [B,packet,PRFMAC.length_two];omega
    have hw' : w.length≤g+1 := hw.trans (Nat.le_succ _)
    have e := BLSAggregatePost.accepted P code K R T pop Q t L (dict g M) (g+1) M B pk x _ _ _ w sig s.2.2 ss bound hq ht hw' hraw store
    exact le_of_eq (congrArg (fun d => accepted d S) e.symm)
end Foundations.BLSClosedAggregate
