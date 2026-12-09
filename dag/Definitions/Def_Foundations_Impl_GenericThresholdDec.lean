import Definitions.Def_Foundations_Impl_GenericThresholdSig
import Definitions.Def_Foundations_ThresholdDec
import Definitions.Def_Foundations_SecretSharing
import Definitions.Def_Foundations_PKE
import Mathlib.Data.List.GetD

/-!
# Share the plaintext and encrypt each share separately

Boneh–Shoup §22.3.1, pp. 946–947. The N public keys are independent.
Each component encrypts the tuple of the associated data and one plaintext share
under ordinary public-key encryption. Decryption checks the associated data and
returns a tagged share. Server keys carry their index so a server can select its
component. The combiner strips the honest success tags and reconstructs the
message with the underlying secret sharing scheme.

Setup invokes N ordinary key generations. Encryption invokes one sharing and N
encryptions. Decoding an honest threshold ciphertext invokes t base decryptions
and one reconstruction. The laws here concern correctness on honest ciphertexts.
-/

namespace Foundations.GenericThresholdDec
open SigabaNeo
open GenericThresholdSig (Word Key iid)

def sp (p : ThresholdDec.Params) : SecretSharing.Params := ⟨p.n,p.t,p.t_pos,p.t_le⟩

def words : SecretSharing.SecretSpace where
  Z := Word
  encZ := Function.Embedding.refl _
  desc := []

def serverKey (i : ℕ) (sk : Word) : Word := encodeTuple [unary (i+1),sk]

def pack (ks : List Key) : Word × Word × Word :=
  let pk := encodeTuple (ks.map Prod.fst)
  (pk, pk, encodeTuple (List.ofFn fun i : Fin ks.length => serverKey i ks[i].2))

/-- Independent encryption of all N authenticated plaintext components. -/
noncomputable def components (p : ThresholdDec.Params) (b : PKE.Params) (E : Impl PKE.sig)
    (pk data shares : Word) : PMF (List Word) :=
  Threshold.seqPMF (List.ofFn fun i : Fin p.n =>
    PKE.enc b E (Threshold.share p.n pk (i+1))
      (encodeTuple [data,Threshold.share p.n shares (i+1)]))

open Classical in
noncomputable def untag (d out : Word) : Word :=
  match out with
  | true :: w => match decodeArgs 2 w with
    | some [a,m] => if a = d then true :: m else []
    | _ => []
  | _ => []

structure Laws (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig)
    (E : Impl PKE.sig) (I : Impl ThresholdDec.sig) : Prop where
  gen : ThresholdDec.keyGen p I = (iid (PKE.keyGen b E) p.n).map pack
  domain : ∀ m d, ThresholdDec.IsMsg p m → ThresholdDec.IsAD p d →
    ∀ w ∈ (SecretSharing.share (Z := words) (sp p) S m).support, ∀ i : Fin p.n,
      PKE.IsMsg b (encodeTuple [d,Threshold.share p.n w (i+1)])
  enc : ∀ keys ∈ (ThresholdDec.keyGen p I).support, ∀ m d, ThresholdDec.IsMsg p m →
    ThresholdDec.IsAD p d → ThresholdDec.enc p I keys.1 m d =
      (SecretSharing.share (Z := words) (sp p) S m).bind fun w =>
        (components p b E keys.1 d w).map encodeTuple
  dec : ∀ (ks : List Key), ks.length = p.n → (∀ k ∈ ks, k ∈ (PKE.keyGen b E).support) →
    ∀ m d, ThresholdDec.IsMsg p m → ThresholdDec.IsAD p d →
    ∀ w ∈ (SecretSharing.share (Z := words) (sp p) S m).support,
    ∀ cs ∈ (components p b E (pack ks).1 d w).support, ∀ i : Fin ks.length,
      ThresholdDec.dec p I (serverKey i ks[i].2) (encodeTuple cs) d =
        (PKE.dec b E ks[i].2 (cs.getD i [])).map (untag d)
  combine : ∀ keys ∈ (ThresholdDec.keyGen p I).support, ∀ m d, ThresholdDec.IsMsg p m →
    ThresholdDec.IsAD p d → ∀ c ∈ (ThresholdDec.enc p I keys.1 m d).support,
    ∀ J, Threshold.IsIndexSet p.n p.t J → ∀ xs, xs.length = p.t →
    (xs.map (true :: ·)) ∈ (ThresholdDec.decAt p I keys.2.2 c d J).support →
      ThresholdDec.combine p I keys.2.1 c d J (xs.map (true :: ·)) =
        (SecretSharing.combine (Z := words) (sp p) S J xs).map (true :: ·)

theorem seq_get (μs : List (PMF Word)) (xs : List Word)
    (h : xs ∈ (Threshold.seqPMF μs).support) :
    xs.length = μs.length ∧ ∀ i : Fin μs.length, xs.getD i [] ∈ μs[i].support := by
  induction μs generalizing xs with
  | nil => simpa [Threshold.seqPMF] using h
  | cons μ μs ih =>
    obtain ⟨x, hx, hy⟩ := (PMF.mem_support_bind_iff ..).mp h
    obtain ⟨ys, hys, rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
    have ht := ih ys hys
    refine ⟨by simp [ht.1], ?_⟩
    intro i
    cases i using Fin.cases with
    | zero => exact hx
    | succ j => exact ht.2 j

theorem seq_pure (ws : List Word) : Threshold.seqPMF (ws.map PMF.pure) = PMF.pure ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change (PMF.pure w).bind (fun x => (Threshold.seqPMF (ws.map PMF.pure)).map (x :: ·)) = _
    simp [ih, PMF.pure_map]

end Foundations.GenericThresholdDec
