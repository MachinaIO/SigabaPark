import Definitions.Def_Foundations_Impl_GenericThresholdSig_CombineCost

/-! # Recognizing the canonical encoding of an authorized set of server indices

Scan the publicly known server indices in order. Consume an index only when its
entire framed unary encoding matches the next input prefix. At termination the
unconsumed suffix and the number of matches characterize admissibility.
-/
namespace Foundations.GenericThresholdSig.IndexScan
open SigabaNeo SigabaNeo.Tape.Prog Turing

def tok (i : ℕ) := MultiTapeTM.frame (unary i)
def enc (is : List ℕ) := encodeTuple (is.map unary)
def scan : List ℕ → Word → List ℕ × Word
  | [], w => ([],w)
  | i::is,w =>
    if w.take (tok i).length = tok i then
      let (js,r) := scan is (w.drop (tok i).length)
      (i::js,r)
    else scan is w

theorem spec (is : List ℕ) (w : Word) :
    (scan is w).1.Sublist is ∧ w = enc (scan is w).1 ++ (scan is w).2 := by
  induction is generalizing w with
  | nil => simp [scan,enc,encodeTuple_nil]
  | cons i is ih =>
    simp only [scan]
    split
    · next he =>
      obtain ⟨hs,hw⟩ := ih (w.drop (tok i).length)
      exact ⟨hs.cons_cons i,by
        simp only [enc,List.map_cons,encodeTuple_cons,List.append_assoc] at hw ⊢
        rw [← hw]
        have hh := (List.take_append_drop (tok i).length w).symm
        rw [he] at hh
        exact hh⟩
    · obtain ⟨hs,hw⟩ := ih w
      exact ⟨hs.cons i,hw⟩

theorem tok_prefix {i j : ℕ} (r : Word) (h : ((tok j ++ r).take (tok i).length) = tok i) : i=j := by
  have he := List.take_append_drop (tok i).length (tok j ++ r)
  rw [h] at he
  have hh := congrArg List.length (MultiTapeTM.frame_append_inj he).1
  simpa [unary] using hh

theorem complete {js is : List ℕ} (h : js.Sublist is) (hn : is.Nodup) :
    scan is (enc js) = (js,[]) := by
  induction h with
  | slnil => simp [scan,enc,encodeTuple_nil]
  | @cons js is i h ih =>
    obtain ⟨hn,hd⟩ := List.nodup_cons.mp hn
    have he : (enc js).take (tok i).length ≠ tok i := by
      intro he
      cases js with
      | nil => simpa [enc,encodeTuple_nil,tok] using he
      | cons j js =>
        change ((tok j ++ enc js).take (tok i).length) = tok i at he
        exact hn (tok_prefix _ he ▸ h.subset (List.mem_cons_self ..))
    simpa [scan,he] using ih hd
  | @cons_cons js is i h ih =>
    have he : enc (i::js) = tok i ++ enc js := by simp [enc,tok,encodeTuple_cons]
    simp [scan,he,ih (List.nodup_cons.mp hn).2]

def indices (n : ℕ) := (Finset.Icc 1 n).sort (· ≤ ·)

theorem recognizes (n t : ℕ) (w : Word) :
    (scan (indices n) w).2 = [] ∧ (scan (indices n) w).1.length = t ↔
      ∃ J, Threshold.IsIndexSet n t J ∧ w = encFinset J := by
  let js := (scan (indices n) w).1
  obtain ⟨hsub,he⟩ := spec (indices n) w
  have hnd := (Finset.sort_nodup (Finset.Icc 1 n) (· ≤ ·))
  constructor
  · rintro ⟨hr,hl⟩
    have hd : js.Nodup := hnd.sublist hsub
    have ho : js.toFinset.sort (· ≤ ·) = js :=
      (List.toFinset_sort _ hd).mpr ((Finset.pairwise_sort ..).sublist hsub)
    refine ⟨js.toFinset,⟨?_,by simpa [List.toFinset_card_of_nodup hd] using hl⟩,?_⟩
    · intro i hi
      have := hsub.subset (List.mem_toFinset.mp hi)
      simpa [indices] using this
    · simpa [encFinset,ho,hr,enc,js] using he
  · rintro ⟨J,hJ,rfl⟩
    have sub : (J.sort (· ≤ ·)).Sublist (indices n) := List.sublist_of_subperm_of_pairwise
      ((Finset.sort_nodup ..).subperm (by intro i hi; simp [indices]; exact Finset.mem_Icc.mp (hJ.1 (by simpa using hi))))
      (Finset.pairwise_sort J (· ≤ ·)) (Finset.pairwise_sort ..)
    have e := complete sub hnd
    change scan (indices n) (encFinset J) = (_,[]) at e
    simp [e,hJ.2]

end Foundations.GenericThresholdSig.IndexScan
