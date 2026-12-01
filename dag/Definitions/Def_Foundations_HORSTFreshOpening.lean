import Definitions.Def_Foundations_HORSTCollisionPort

/-! # A fresh HORST opening yields a preimage or a native hash collision
At any previously unopened index of an accepted signature, its preimage
either matches the public leaf digest or the explicit post-processing tape
machine recovers a pair of legal colliding hash inputs. -/
namespace Foundations.HORSTFreshOpening
open SigabaNeo MerkleTree HORSTPathMachine
open HORST (Index)
theorem split (q : Params) (k : ℕ) (ht : 0<q.digestLen) (H : Impl CRHash.sig)
    (f : W → W → W) (hf : CompressesBy q k H f) (wd : CRHash.WellDefined (hParams q k) H)
    (key : W) (hk : key∈(CRHash.setup (hParams q k) H).support)
    (secret : Index q.depth → W) (width : ∀ i,(secret i).length=q.itemLen)
    (signed forged : Finset (Index q.depth)) (neq : forged≠signed) (weight : signed.card≤forged.card)
    (alleged : (i : forged) → W × List W)
    (accepted : ∀ i : forged,HORST.climb (node (f key)) q.depth i (f key (alleged i).1) (alleged i).2 =
      some (HORST.tree (node (f key)) q.depth (f key ∘ secret)))
    (shape : ∀ i,(alleged i).1.length=q.itemLen ∧ (alleged i).2.length=q.depth ∧ ∀ z∈(alleged i).2,z.length=q.digestLen) :
    ∃ i : forged,(i:Index q.depth)∉signed ∧
      (f key (alleged i).1=f key (secret i) ∨
       ∃ u v : W,(MTP.postQP q k H).run (encodeTuple [HORSTCollisionPort.input q i
         (HORST.tree (node (f key)) q.depth (f key ∘ secret)) (alleged i).1 (secret i)
         (alleged i).2 (HORST.siblings (node (f key)) q.depth (f key ∘ secret) i),key])=PMF.pure (encodeTuple [u,v]) ∧
         u≠v ∧ (u.length=q.itemLen ∨ u.length=2*q.digestLen) ∧
         (v.length=q.itemLen ∨ v.length=2*q.digestLen) ∧ f key u=f key v) := by
  classical
  obtain ⟨j,hj,hs⟩ : ∃ j,j∈forged ∧ j∉signed := by
    by_contra! h
    exact neq (Finset.eq_of_subset_of_card_le h weight)
  let i : forged:=⟨j,hj⟩
  refine ⟨i,hs,?_⟩
  by_cases he : f key (alleged i).1=f key (secret i)
  · exact Or.inl he
  right
  have hashlen:=MTQ.length_f_of_wd q k H f hf wd key hk
  let xs:=leaves q.depth secret
  have xl : xs.length=2^q.depth := count ..
  have xw : ∀ x∈xs,x.length=q.itemLen := by
    intro x hx;obtain ⟨j,rfl⟩:=membership q.depth secret x hx;exact width j
  have rl:=length_root (f key) q.itemLen q.digestLen hashlen q.depth xs xl xw
  change (root (f key) q.depth (leaves q.depth secret)).length=q.digestLen at rl
  rw [rootLaw] at rl
  have sw:=length_mem_path (f key) q.itemLen q.digestLen hashlen q.depth (leaves q.depth secret)
    (slot q.depth i) xl xw
  rw [pathLaw] at sw
  exact HORSTCollisionPort.collision q k ht H f hf wd key hk i _ _ _ _ _ rl (shape i).1 (width i)
    (fun eq => he (congrArg (f key) eq)) (shape i).2.1 (HORST.length_siblings ..)
    (shape i).2.2 (by simpa using sw) (accepted i) (HORST.honest_path (node (f key)) q.depth (f key ∘ secret) i)
end Foundations.HORSTFreshOpening
