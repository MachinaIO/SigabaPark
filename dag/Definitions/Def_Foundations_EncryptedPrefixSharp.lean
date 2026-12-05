import Definitions.Def_Foundations_EncryptedPrefixBound
import Definitions.Def_Foundations_CommonSuffixMixture

/-! # The two-reduction bound for encrypted extendable prefix-free functions
Apply the single common-suffix test to the independent ideal transcript. Its
inner PRF term is charged once. The outer reduction is a clocked tape machine. -/
namespace Foundations.EncryptedPrefixSharp
open SigabaNeo Cslib PrefixFreePRF HashExtensionBlock HashExtensionPair CommonSuffixMixture
open HashComposeMachineView HashComposeMachineSwitch HashComposeMachineBound EncryptedPrefixBound

theorem bad {M : Type} [Fintype M] [DecidableEq M] (p : Params) (I : Impl PRF.sig)
    (msg : M ↪ Msg) (hm : ∀ i, admissible p (msg i)) (hw : WellFormed p I)
    (hs : PrefixFreeSecure p I) (he : extendable p I) (L Q : ℕ) (hl : ∀ i,(msg i).length ≤ L)
    (space : L*Q < 2^p.blockLen) (S : Finset M) (hlen : S.card ≤ Q) :
    prob (Probability.PMF.uniformOfFintype (Key p)) (fun k => ¬Set.InjOn (inner p I msg k) (S : Set M))
      ≤ error p msg Q := by
  let enum := (Fintype.equivFin S).symm
  let e := enum.toEmbedding.trans (Function.Embedding.subtype (· ∈ S))
  let b : Batch M Q := ⟨⟨Fintype.card S,by simp;omega⟩,e⟩
  have h := each p I hw hs he msg hm L Q hl space b
  have recover (k : Key p) (m : M) : PRF.funWord (inner p I msg k m) = value p I (PRF.funWord k) (msg m) := by
    have hl := hw (PRF.funWord k) (msg m) (PRF.funWord_length k) (hm m).1 (value p I (PRF.funWord k) (msg m))
      (by rw [(pure_eval p I (PRF.funWord k) (msg m)).choose_spec]; exact (PMF.mem_support_pure_iff ..).2 rfl)
    unfold EncryptedPrefixBound.inner
    rw [←hl,PRF.funWord_wordFun]
  have eq (k : Key p) : Function.Injective (value p I (PRF.funWord k) ∘ (b.2.trans msg)) ↔
      Set.InjOn (inner p I msg k) (S : Set M) := by
    constructor
    · intro hin x hx y hy same
      obtain ⟨i,hi⟩ := enum.surjective (⟨x,hx⟩ : S)
      obtain ⟨j,hj⟩ := enum.surjective (⟨y,hy⟩ : S)
      have hxi : e i=x := congrArg Subtype.val hi
      have hyj : e j=y := congrArg Subtype.val hj
      have hval := congrArg PRF.funWord same
      rw [recover,recover] at hval
      have id : i=j := hin (a₁:=i) (a₂:=j) (by change value p I _ (msg (e i))=value p I _ (msg (e j)); rwa [hxi,hyj])
      exact hxi.symm.trans ((congrArg e id).trans hyj)
    · intro hin i j v
      apply e.injective
      exact hin (enum i).property (enum j).property (congrArg (PRF.wordFun p.outLen) v)
  unfold CommonSuffixBound.original prob at h
  change (((Probability.PMF.uniformOfFintype (Key p)).map PRF.funWord).toOuterMeasure _).toReal ≤ _ at h
  rw [PMF.toOuterMeasure_map_apply] at h
  simpa only [Set.preimage,Set.mem_setOf_eq,eq,prob] using h

theorem security {M Y : Type} [Fintype M] [DecidableEq M] [Fintype Y] [Nonempty Y]
    (p : Params) (I : Impl PRF.sig) (msg : M ↪ Msg) (hm : ∀ i, admissible p (msg i))
    (hw : WellFormed p I) (hs : PrefixFreeSecure p I) (he : extendable p I)
    (c : Codec M Y) (d : Codec (Digest p) Y) (A : Machine 1) (x : List Bool)
    (ℓ B L bits : ℕ) (hl : ∀ i,(msg i).length ≤ ℓ) (space : ℓ*A.time < 2^p.blockLen)
    (enc : Encoder c d (inner p I msg) A.time B)
    (sz : ∀ z y, (d.encodeReply z y).length ≤ L) (F : PMF (Digest p → Y))
    (prf : ∀ R : Machine 1, IndistBits bits R.cost (win d R x F)
      (win d R x (Probability.PMF.uniformOfFintype (Digest p → Y)))) :
    |win c A x (composeLaw (Probability.PMF.uniformOfFintype (Key p)) (inner p I msg) F) -
      win c A x (Probability.PMF.uniformOfFintype (M → Y))| ≤
    Real.sqrt ((budget enc L * A.cost : ℕ)/(2:ℝ)^bits) + error p msg A.time := by
  let μ := Probability.PMF.uniformOfFintype (Key p)
  let h := inner p I msg
  let U := Probability.PMF.uniformOfFintype (Digest p → Y)
  apply (abs_sub_le _ (win c A x (composeLaw μ h U)) _).trans
  exact add_le_add (outer_gap μ h c d A x B L bits enc sz F prf)
    (switch_on_sets μ h c A x (error p msg A.time) (by unfold error; positivity)
      (bad p I msg hm hw hs he ℓ A.time hl space))

end Foundations.EncryptedPrefixSharp
