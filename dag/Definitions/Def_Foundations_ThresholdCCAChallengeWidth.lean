import Definitions.Def_Foundations_ThresholdCCAChallengePort

/-! # One capacity for all supported challenge coins and auxiliary encryption outcomes -/
namespace Foundations.ThresholdCCAChallengeWidth
open SigabaNeo SigabaNeo.Tape.Prog Turing Cslib GGMHM GenericThresholdDec GenericThresholdDecC
open GenericThresholdSig (Word)

def capacity (n k e params pk set ad st : ℕ) :=
  20*(1+k+params+pk+set+ad+st+n*(2*k+1)+n*(2*e+1))

theorem fits (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig) (E : Impl PKE.sig)
    (k : ℕ) (j : Fin p.n) (L : Finset ℕ) (ks : List Word) (m d st w : Word)
    (width : FixedWidth words (sp p) S (ThresholdDec.IsMsg p) k)
    (auth : Threshold.IsIndexSet p.n (p.t-1) L) (hn : ks.length=p.n) (msg : ThresholdDec.IsMsg p m)
    (hw : w∈(SecretSharing.share (Z:=words) (sp p) S m).support) :
    ThresholdCCAPrepare.Fits p b E (capacity p.n k (PKE.cost E) (PKE.paramsWord b).length
      (encodeTuple ks).length (encFinset L).length d.length st.length) k j L ks w d st := by
  have pieces := width m msg w hw
  have part (i : Fin p.n) : (Threshold.share p.n w (i+1)).length=k :=
    component_width width msg hw (show Fin (sp p).n from i)
  have word : w.length≤p.n*(2*k+1) := by
    obtain ⟨xs,len,rfl,h⟩ := pieces
    exact tuple_bound xs p.n k len.le (fun x hx => (h x hx).le)
  have mask := ThresholdDecCipherBatch.masked_len p.n k j L w part
  refine ⟨auth,hn,?_,?_,?_,?_,?_,?_,?_,?_,pieces,?_,?_,?_⟩
  · intro x hx
    obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp hx
    unfold capacity
    simp only [encodeTuple_append',encodeTuple_cons,List.length_append,MultiTapeTM.length_frame];omega
  all_goals try (unfold capacity;omega)
  · simp [ThresholdCCAPrepare.request,part,Hybrid.fill,GGM.length_encodeTuple',capacity];omega
  · intro xs hx
    unfold ThresholdCCAPrepare.draws at hx
    rw [←ThresholdDecCipherBatch.local_law] at hx
    obtain ⟨len,h⟩ := Bounds.component_bounds _ _ _ _ _ _ hx
    have bound := tuple_bound xs p.n (PKE.cost E) len.le h
    unfold capacity;omega

open MerkleBounds in
theorem polynomial {ι : Type} {z n k e params pk set ad st : ι → ℕ}
    (hn : Poly z n) (hk : Poly z k) (he : Poly z e) (hp : Poly z params)
    (hpk : Poly z pk) (hset : Poly z set) (had : Poly z ad) (hst : Poly z st) :
    Poly z (fun i => capacity (n i) (k i) (e i) (params i) (pk i) (set i) (ad i) (st i)) :=
  (const 20).mul (((((((((const 1).add hk).add hp).add hpk).add hset).add had).add hst).add
    (hn.mul (((const 2).mul hk).add (const 1)))).add (hn.mul (((const 2).mul he).add (const 1))))

end Foundations.ThresholdCCAChallengeWidth
