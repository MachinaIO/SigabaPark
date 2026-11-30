import Definitions.Def_Foundations_Impl_GenericThresholdSig_EmbeddedKey

/-! # Simulating threshold setup and signing at a fixed honest index -/
namespace Foundations.GenericThresholdSig.SecurityTrace
open SigabaNeo Threshold

private theorem at_index {n : ℕ} (f : Fin n → Word) (j : ℕ) (hj : j ∈ Finset.Icc 1 n) :
    share n (encodeTuple (List.ofFn f)) j = f ⟨j-1,by simp only [Finset.mem_Icc] at hj; omega⟩ := by
  unfold share
  rw [show decodeTuple n (encodeTuple (List.ofFn f)) = List.ofFn f by
    simpa only [List.length_ofFn] using decodeTuple_encodeTuple (List.ofFn f)]
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn]; simp only [Finset.mem_Icc] at hj; omega),
    List.getElem_ofFn]

def hidden {n : ℕ} (j : Fin n) (secrets : Fin n → Word) (i : Fin n) : Word :=
  if i=j then [] else secrets i

/-- The simulator can answer setup using a blank secret at the target position. -/
theorem setup_projection {n : ℕ} (j : Fin n) (secrets : Fin n → Word) (L : Finset ℕ)
    (hL : L ⊆ Finset.Icc 1 n) (honest : j.val+1 ∉ L) :
    sharesAt n (encodeTuple (List.ofFn (hidden j secrets))) L =
      sharesAt n (encodeTuple (List.ofFn secrets)) L := by
  unfold sharesAt
  apply List.map_congr_left
  intro i hi
  have mem : i ∈ L := by simpa using hi
  have pos := hL mem
  rw [at_index _ i pos,at_index _ i pos]
  unfold hidden
  rw [if_neg]
  intro eq
  have ix := congrArg Fin.val eq
  simp only at ix
  simp only [Finset.mem_Icc] at pos
  exact honest ((show j.val+1=i by omega) ▸ mem)

noncomputable def signingReplies (p : ThresholdSig.Params) (b : Signature.Params) (S : Impl Signature.sig)
    (j : Fin p.n) (secrets : Fin p.n → Word) (m : Word) (targetReply : PMF Word) :=
  seqPMF (((Finset.Icc 1 p.n).sort (· ≤ ·)).map fun i =>
    if i=j.val+1 then targetReply else
      Signature.sign b S (share p.n (encodeTuple (List.ofFn secrets)) i) m)

/-- One target signing query and fresh local signatures give exactly the full threshold reply.
The ordinary signing oracle records the target message once, including repeated queries. -/
theorem signing_projection (p : ThresholdSig.Params) (b : Signature.Params) (S : Impl Signature.sig)
    (I : Impl ThresholdSig.sig) (B : ℕ) (law : Laws p b S I B) (lens : b.msgLens=p.msgLens)
    (keys : Fin p.n → Key) (okKeys : ∀ i, keys i ∈ (Signature.keyGen b S).support)
    (j : Fin p.n) (m : Word) (hm : ThresholdSig.IsMsg p m) (log : List (Word × Word)) :
    signingReplies p b S j (hidden j (fun i => (keys i).2)) m
      ((Signature.signOracle b S none (keys j).2 (0,m) log).map Prod.fst) =
    ThresholdSig.signAt p I (encodeTuple (List.ofFn (fun i => (keys i).2))) m (Finset.Icc 1 p.n) := by
  have hb : Signature.IsMsg b m := by simpa [Signature.IsMsg,ThresholdSig.IsMsg,lens] using hm
  unfold signingReplies ThresholdSig.signAt sharesAt
  simp only [List.map_map]
  apply congrArg seqPMF
  apply List.map_congr_left
  intro i hi
  have mem : i ∈ Finset.Icc 1 p.n := by simpa using hi
  simp only [Function.comp_apply,at_index _ i mem]
  let a : Fin p.n := ⟨i-1,by simp only [Finset.mem_Icc] at mem;omega⟩
  rw [law.sign (keys a) (okKeys a) m hm]
  by_cases h : i=j.val+1
  · have eq : a=j := Fin.ext (by simp [a,h])
    rw [if_pos h,eq]
    simp [Signature.signOracle,hb,PMF.map_comp,Function.comp_def]
    exact PMF.map_id _
  · have ne : a ≠ j := by
      intro eq
      have ix := congrArg Fin.val eq
      change i-1=j.val at ix
      simp only [Finset.mem_Icc] at mem
      omega
    simp only [if_neg h,hidden]
    rw [if_neg ne]

end Foundations.GenericThresholdSig.SecurityTrace
