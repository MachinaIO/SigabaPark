import Definitions.Def_Foundations_Impl_GenericThresholdDecC_Base

/-! # The encryption hybrids for threshold AD-only CCA security

On an encryption query, replace the first r uncorrupted components by
encryptions of fixed-width zeros. At the endpoint only the corrupted
share projection remains; perfect sharing privacy identifies both endpoints.
-/
namespace Foundations.GenericThresholdDecC.Hybrid
open SigabaNeo
open GenericThresholdSig (Word)
open GenericThresholdDec (sp words)

def fill (k : ℕ) : Word := List.replicate k false
def component (k r : ℕ) (L : Finset ℕ) (j : ℕ) (x : Word) : Word :=
  if j ≤ r ∧ j ∉ L then fill k else x

noncomputable def batch (p : ThresholdDec.Params) (b : PKE.Params) (E : Impl PKE.sig) (pk d : Word)
    (msg : ℕ → Word) := Threshold.seqPMF (List.ofFn (fun i : Fin p.n =>
      PKE.enc b E (Threshold.share p.n pk (i+1)) (encodeTuple [d,msg (i+1)])))

noncomputable def reply (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig) (E : Impl PKE.sig)
    (k r : ℕ) (L : Finset ℕ) (pk m d : Word) :=
  (SecretSharing.share (Z:=words) (sp p) S m).bind (fun w =>
    (batch p b E pk d (fun j => component k r L j (Threshold.share p.n w j))).map encodeTuple)

theorem start (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig) (E : Impl PKE.sig)
    (k : ℕ) (L : Finset ℕ) (pk m d : Word) : reply p b S E k 0 L pk m d =
    (SecretSharing.share (Z:=words) (sp p) S m).bind (fun w => (GenericThresholdDec.components p b E pk d w).map encodeTuple) := by
  simp [reply,batch,GenericThresholdDec.components,component]

noncomputable def fromView (k : ℕ) (L : Finset ℕ) (v : Option (List Word)) (j : ℕ) : Word :=
  if j ∈ L then (v.getD []).getD ((L.sort (· ≤ ·)).idxOf j) [] else fill k

theorem endpoint (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig) (E : Impl PKE.sig)
    (k : ℕ) (width : FixedWidth words (sp p) S (ThresholdDec.IsMsg p) k) (L : Finset ℕ) (pk m d : Word)
    (hm : ThresholdDec.IsMsg p m) :
    reply p b S E k p.n L pk m d =
      (SecretSharing.sharesAtLaw (Z:=words) (sp p) S m L).bind (fun v => (batch p b E pk d (fromView k L v)).map encodeTuple) := by
  unfold reply SecretSharing.sharesAtLaw
  rw [PMF.bind_map]
  apply Cslib.Probability.PMF.bind_congr_on_support
  intro w hw
  obtain ⟨xs,hn,rfl,_⟩ := width m hm w hw
  change xs.length=p.n at hn
  let js := L.sort (· ≤ ·)
  let v := js.map (fun j => xs.getD (j-1) [])
  have dv : decodeArgs (sp p).n (encodeTuple xs) = some xs := by
    change decodeArgs p.n _ = _
    rw [← hn]; exact CPACipher.decodeArgs_encodeTuple xs
  have dt : decodeTuple p.n (encodeTuple xs) = xs := hn ▸ decodeTuple_encodeTuple xs
  have e : SecretSharing.restrict (sp p) L (encodeTuple xs) = some v := by simp [SecretSharing.restrict,dv,v,js]
  simp only [Function.comp_apply,e]
  unfold batch
  congr 3
  funext i
  have hi : i.val+1 ≤ p.n := i.isLt
  by_cases h : i.val+1 ∈ L
  · have hj : i.val+1 ∈ js := by simpa [js] using h
    have ix := List.idxOf_lt_length_of_mem hj
    have ix' : js.idxOf (i.val+1) < v.length := by simpa [v] using ix
    have sel : v.getD (js.idxOf (i.val+1)) [] = xs.getD (i.val+1-1) [] := by
      rw [List.getD_eq_getElem _ _ ix']; simp [v,List.getElem_idxOf]
    simp [component,fromView,h,← show js = L.sort (· ≤ ·) from rfl,Threshold.share,dt]
    simpa using congrArg (fun y => PKE.enc b E ((decodeTuple p.n pk)[i.val]?.getD []) (encodeTuple [d,y])) sel.symm
  · simp [component,fromView,hi,h]

theorem middle_equal (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig) (E : Impl PKE.sig)
    (k : ℕ) (width : FixedWidth words (sp p) S (ThresholdDec.IsMsg p) k)
    (priv : SecretSharing.Secure (Z:=words) (sp p) S) (L : Finset ℕ) (hL : Threshold.IsIndexSet p.n (p.t-1) L)
    (pk m₀ m₁ d : Word) (h₀ : ThresholdDec.IsMsg p m₀) (h₁ : ThresholdDec.IsMsg p m₁) :
    reply p b S E k p.n L pk m₀ d = reply p b S E k p.n L pk m₁ d := by
  rw [endpoint _ _ _ _ _ width _ _ _ _ h₀,endpoint _ _ _ _ _ width _ _ _ _ h₁,priv m₀ m₁ L hL]

theorem query_lengths (p : ThresholdDec.Params) (S : Impl SecretSharing.sig) (k : ℕ)
    (width : FixedWidth words (sp p) S (ThresholdDec.IsMsg p) k)
    (m d : Word) (hm : ThresholdDec.IsMsg p m) (w : Word)
    (hw : w ∈ (SecretSharing.share (Z:=words) (sp p) S m).support) (i : Fin p.n) :
    (encodeTuple [d,Threshold.share p.n w (i+1)]).length = (encodeTuple [d,fill k]).length := by
  rw [GenericThresholdDec.SecurityInterface.component_lengths]
  simpa [fill,sp] using component_width width hm hw (show Fin (sp p).n from i)

end Foundations.GenericThresholdDecC.Hybrid
