import Definitions.Def_Foundations_ThresholdSig
import Definitions.Def_Foundations_Signature

/-!
# Threshold signing with independent ordinary signing keys

Boneh–Shoup §22.2.1, pp. 932–933. The combiner checks the ordinary signatures
against their respective public keys and blames the indices of invalid shares.
A signature encodes its index set and the ordered list of signatures. Setup
costs N ordinary key generations, signing costs t signatures, and the combiner
and verifier each check t ordinary signatures in an honest execution.
-/

namespace Foundations.GenericThresholdSig
open SigabaNeo Threshold

abbrev Word := List Bool
abbrev Key := Word × Word

noncomputable def iid (μ : PMF Key) : ℕ → PMF (List Key)
  | 0 => PMF.pure []
  | n+1 => μ.bind fun k => (iid μ n).map (k :: ·)

def pack (ks : List Key) : Word × Word × Word :=
  let pk := encodeTuple (ks.map Prod.fst)
  (pk, pk, encodeTuple (ks.map Prod.snd))

def signature (J : Finset ℕ) (ws : List Word) : Word := encodeTuple [encFinset J, encodeTuple ws]

/-- Public validity of one ordinary signature. The verifier is deterministic. -/
def ok (p : Signature.Params) (S : Impl Signature.sig) (pk m w : Word) : Prop :=
  ∀ v ∈ (Signature.verify p S pk m w).support, v = [true]

open Classical in
noncomputable def bad (p : Signature.Params) (S : Impl Signature.sig)
    (n : ℕ) (pk m : Word) (J : Finset ℕ) (ws : List Word) : Finset ℕ :=
  (((J.sort (· ≤ ·)).zip ws).filter (fun jw =>
    ¬ ok p S (share n pk jw.1) m jw.2)).toFinset.image Prod.fst

def valid (p : Signature.Params) (S : Impl Signature.sig) (n t : ℕ)
    (bound : ℕ) (pk m w : Word) : Prop := ∃ J ws, IsIndexSet n t J ∧ ws.length = t ∧
    (∀ x ∈ ws, x.length ≤ bound) ∧ w = signature J ws ∧ bad p S n pk m J ws = ∅

open Classical in
structure Laws (p : ThresholdSig.Params) (base : Signature.Params) (S : Impl Signature.sig)
    (I : Impl ThresholdSig.sig) (bound : ℕ) : Prop where
  width : ∀ k ∈ (Signature.keyGen base S).support, ∀ m, ThresholdSig.IsMsg p m →
    ∀ w ∈ (Signature.sign base S k.2 m).support, w.length ≤ bound
  gen : ThresholdSig.keyGen p I = (iid (Signature.keyGen base S) p.n).map pack
  sign : ∀ k ∈ (Signature.keyGen base S).support, ∀ m, ThresholdSig.IsMsg p m → ThresholdSig.sign p I k.2 m = Signature.sign base S k.2 m
  verify : ∀ keys ∈ (ThresholdSig.keyGen p I).support, ∀ m w, ThresholdSig.IsMsg p m → ThresholdSig.verify p I keys.1 m w =
    PMF.pure [decide (valid base S p.n p.t bound keys.1 m w)]
  combine : ∀ keys ∈ (ThresholdSig.keyGen p I).support, ∀ m J ws, ThresholdSig.IsMsg p m → IsIndexSet p.n p.t J → ws.length = p.t →
    (∀ w ∈ ws, w.length ≤ bound) →
    ThresholdSig.combine p I keys.2.1 m J ws = PMF.pure
      (if bad base S p.n keys.2.1 m J ws = ∅ then true :: signature J ws
       else false :: encFinset (bad base S p.n keys.2.1 m J ws))

theorem iid_support (μ : PMF Key) (n : ℕ) (ks : List Key) (h : ks ∈ (iid μ n).support) :
    ks.length = n ∧ ∀ k ∈ ks, k ∈ μ.support := by
  induction n generalizing ks with
  | zero =>
    have he : ks = [] := by simpa [iid] using h
    simp [he]
  | succ n ih =>
    obtain ⟨k, hk, hks⟩ := (PMF.mem_support_bind_iff ..).mp h
    obtain ⟨rest, hr, rfl⟩ := (PMF.mem_support_map_iff ..).mp hks
    obtain ⟨hl, hall⟩ := ih rest hr
    exact ⟨by simp [hl], by simpa using And.intro hk hall⟩

theorem seq_valid {ι : Type} (f : ι → PMF Word) (R : ι → Word → Prop)
    (js : List ι) (hf : ∀ j ∈ js, ∀ w ∈ (f j).support, R j w)
    (ws : List Word) (h : ws ∈ (seqPMF (js.map f)).support) :
    ws.length = js.length ∧ ∀ z ∈ js.zip ws, R z.1 z.2 := by
  induction js generalizing ws with
  | nil => simpa [seqPMF] using h
  | cons j js ih =>
    obtain ⟨w, hw, ht⟩ := (PMF.mem_support_bind_iff ..).mp h
    obtain ⟨tail, htail, rfl⟩ := (PMF.mem_support_map_iff ..).mp ht
    obtain ⟨hl, hh⟩ := ih (fun x hx => hf x (by simp [hx])) tail htail
    exact ⟨by simp [hl], by simpa using And.intro (hf j (by simp) w hw) hh⟩

end Foundations.GenericThresholdSig
