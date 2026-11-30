import Definitions.Def_Foundations_HashComposeMachineBound
import Definitions.Def_Foundations_HashExtensionMulti

/-! # An independent PRF applied to an extendable prefix-free PRF
The inner pair reduction is the explicit two-query machine of Theorem 7.3.
Its cost term is charged per unordered input pair. -/
namespace Foundations.EncryptedPrefixBound
open Cslib SigabaNeo PrefixFreePRF HashExtensionBlock HashExtensionPair
open HashComposeMachineView HashComposeMachineSwitch HashComposeMachineBound
open MeasureTheory
local instance : MeasurableSpace (List Bool) := ⊤

abbrev Key (p : Params) := Fin p.keyLen → Bool
abbrev Digest (p : Params) := Fin p.outLen → Bool

noncomputable def inner {M : Type} (p : Params) (I : Impl PRF.sig) (msg : M → Msg) (k : Key p) (m : M) : Digest p :=
  PRF.wordFun p.outLen (value p I (PRF.funWord k) (msg m))

theorem pairs {M : Type} (p : Params) (I : Impl PRF.sig) (msg : M ↪ Msg)
    (hm : ∀ m, admissible p (msg m)) (hw : WellFormed p I) (hp : 0<p.blockLen)
    (hs : PrefixFreeSecure p I) (he : extendable p I) (a b : M) (ne : a≠b) :
    prob (Probability.PMF.uniformOfFintype (Key p)) (fun k => inner p I msg k a = inner p I msg k b) ≤ errorBound p := by
  have len (k : Key p) (m : M) : (value p I (PRF.funWord k) (msg m)).length = p.outLen :=
    hw (PRF.funWord k) (msg m) (PRF.funWord_length k) (hm m).1 (value p I (PRF.funWord k) (msg m)) (by rw [(pure_eval p I (PRF.funWord k) (msg m)).choose_spec]; exact (PMF.mem_support_pure_iff ..).2 rfl)
  have recover (k : Key p) (m : M) : PRF.funWord (inner p I msg k m) = value p I (PRF.funWord k) (msg m) := by
    unfold inner
    rw [← len k m,PRF.funWord_wordFun]
  have same (k : Key p) : inner p I msg k a = inner p I msg k b ↔
      value p I (PRF.funWord k) (msg a) = value p I (PRF.funWord k) (msg b) :=
    ⟨fun eq => (recover k a).symm.trans ((congrArg PRF.funWord eq).trans (recover k b)),
     fun eq => congrArg (PRF.wordFun p.outLen) eq⟩
  have h := pairMeasure p I hp hw hs he (msg a) (msg b) (hm a) (hm b) (fun e => ne (msg.injective e))
  unfold Measure.real at h
  rw [PMF.toMeasure_apply_eq_toOuterMeasure_apply _ (by trivial)] at h
  unfold prob
  change (((Probability.PMF.uniformOfFintype (Key p)).map PRF.funWord).toOuterMeasure _).toReal ≤ _ at h
  rw [PMF.toOuterMeasure_map_apply] at h
  simpa only [same,Set.preimage,Set.mem_setOf_eq] using h

theorem security {M Y : Type} [Fintype M] [DecidableEq M] [Fintype Y] [Nonempty Y]
    (p : Params) (I : Impl PRF.sig) (msg : M ↪ Msg) (hm : ∀ m, admissible p (msg m))
    (hw : WellFormed p I) (hp : 0<p.blockLen) (hs : PrefixFreeSecure p I) (he : extendable p I)
    (c : Codec M Y) (d : Codec (Digest p) Y) (A : Machine 1) (x : List Bool)
    (B L bits : ℕ) (enc : Encoder c d (inner p I msg) A.time B)
    (sz : ∀ z y, (d.encodeReply z y).length ≤ L) (F : PMF (Digest p → Y))
    (prf : ∀ R : Machine 1, IndistBits bits R.cost (win d R x F)
      (win d R x (Probability.PMF.uniformOfFintype (Digest p → Y)))) :
    |win c A x (composeLaw (Probability.PMF.uniformOfFintype (Key p)) (inner p I msg) F) -
      win c A x (Probability.PMF.uniformOfFintype (M → Y))| ≤
    Real.sqrt ((budget enc L * A.cost : ℕ)/(2:ℝ)^bits) + (A.time.choose 2 : ℝ)*errorBound p := by
  exact HashComposeMachineBound.security _ _ c d A x B L bits enc sz F prf
    (errorBound p) (by unfold errorBound; positivity) (pairs p I msg hm hw hp hs he)

end Foundations.EncryptedPrefixBound
