import Definitions.Def_Foundations_ThresholdCCAOpenWidth

/-! # Bounds for the complete opening reply on every host transcript -/
namespace Foundations.ThresholdCCAReplyWidth
open SigabaNeo Cslib GenericThresholdDecC
open GenericThresholdSig (Word)

private theorem batch {ι : Type} [DecidableEq ι] (ids : List ι) (j : ι) (a : Word) (D : ι → PMF Word) (B : ℕ)
    (h : a.length≤B) (bound : ∀ i w,w∈(D i).support → w.length≤B) (xs : List Word)
    (hx : xs∈(ThresholdOracleBatch.batch ids j (PMF.pure a) D).support) :
    (encodeTuple xs).length ≤ ids.length*(2*B+1) := by
  let f := fun i => if i=j then PMF.pure a else D i
  have hyp := GenericThresholdSig.seq_valid f (fun _ w => w.length≤B) ids (by
    intro i _ w hw
    by_cases eq : i=j
    · obtain rfl : w=a := by simpa [f,eq] using hw
      exact h
    · exact bound i w (by simpa [f,eq] using hw)) xs hx
  apply GenericThresholdDec.tuple_bound _ _ _ hyp.1.le
  intro w hw
  obtain ⟨i,idx,rfl⟩ := List.mem_iff_getElem.mp hw
  have i' : i < ids.length := by omega
  exact hyp.2 (ids[i],xs[i]) (List.mem_iff_getElem.mpr ⟨i,by simp [idx,i'],by simp⟩)

theorem opening {τ : Type} (p : ThresholdDec.Params) (b : PKE.Params) (E : Impl PKE.sig)
    (j : Fin p.n) (raw : Fin p.n → Word) (c d : Word) (O : Adaptive.Host τ) (u : τ)
    (ans : ∀ q y,y∈(O (PKE.decOp,q) u).support → y.1.length≤PKE.cost E+1) (r : Word × τ)
    (hr : r∈(Adaptive.decrypt p b E j raw c d O [] u).support) : r.1.length≤p.n*(2*(PKE.cost E+1)+1) := by
  simp only [Adaptive.decrypt] at hr
  split at hr
  · simp only [ThresholdOracleBatch.exchange,Adaptive.targetDec,List.map_nil,List.not_mem_nil,ite_false,
      PMF.mem_support_map_iff,PMF.mem_support_bind_iff] at hr
    obtain ⟨z,⟨v,⟨y,hy,rfl⟩,xs,hx,rfl⟩,rfl⟩ := hr
    have lim := batch (List.finRange p.n) j (GenericThresholdDec.untag d y.1) _ (PKE.cost E+1)
      ((ThresholdCCAOpenResume.untag_length ..).trans (ans _ _ hy)) (by
        intro i w hw
        obtain ⟨m,hm,rfl⟩ := (PMF.mem_support_map_iff ..).mp hw
        have ht := ElGamalR.length_out1_le E PKE.Alg.dec (PKE.paramsWord b) _ m hm
        exact (ThresholdCCAOpenResume.untag_length d (canonical b m)).trans ((ThresholdCCAOpenWidth.canonical_length b m).trans (by unfold PKE.cost;omega))) xs hx
    simpa using lim
  · obtain rfl := (PMF.mem_support_pure_iff ..).mp hr
    exact GenericThresholdDec.tuple_bound _ _ _ (by simp) (by intro w h;obtain rfl := List.eq_of_mem_replicate h;simp)

end Foundations.ThresholdCCAReplyWidth
