import Definitions.Def_Foundations_Yao_Select

/-!
# Comparing Yao's candidate output against honest token pairs

The candidate need not parse as a tuple. Compare consecutive fixed-size slices
of its raw bits with the two framed tokens and require the final suffix to be empty.
This recognizes exactly the candidates accepted by decodeFn, including the empty
tuple for a circuit without outputs.
-/

namespace Foundations.Yao.DecodeScan

open SigabaNeo SigabaNeo.Tape Cslib Turing MultiTapeTM Garbling Select

def scan (n : ℕ) : List Pair → List Bool → Option (List Bool)
  | [], w => if w = [] then some [] else none
  | u :: us, w =>
    let t := w.take (2*n+1)
    let rest := w.drop (2*n+1)
    if t = frame u.1 then (scan n us rest).map (false :: ·)
    else if t = frame u.2 then (scan n us rest).map (true :: ·)
    else none

private theorem pick_pair (u : Pair) (b : Bool) : pick (pair u) b = if b then u.2 else u.1 := by
  unfold pick pair
  rw [decodeArgs_encodeTuple' (n := 2) [u.1,u.2] rfl]
  cases b <;> rfl

private theorem eq_slice (n : ℕ) (w y r : List Bool) (hw : w.length = n) :
    (frame y ++ r).take (2*n+1) = frame w ↔ y = w := by
  constructor
  · intro ht
    have he := List.take_append_drop (2*n+1) (frame y ++ r)
    rw [ht] at he
    exact (frame_append_inj he.symm).1
  · rintro rfl
    rw [← hw, ← length_frame, List.take_left]

theorem scan_encoded (n : ℕ) (us : List Pair) (ys : List (List Bool)) (hg : good n us) :
    scan n us (encodeTuple ys) = decAll (us.map pair) ys := by
  induction us generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => simp [scan, decAll, Prog.encodeTuple_cons, frame, List.append_eq_nil_iff]
  | cons u us ih =>
    have hu := hg u (by simp)
    have ht : good n us := fun v h => hg v (by simp [h])
    cases ys with
    | nil =>
      have hnon (v : List Bool) : frame v ≠ [] := by simp [frame]
      simp [scan, Prog.encodeTuple_nil, hnon, Ne.symm (hnon u.1), Ne.symm (hnon u.2), decAll]
    | cons y ys =>
      rw [Prog.encodeTuple_cons]
      simp only [scan, List.map_cons, decAll, decBit, pick_pair, Bool.false_eq_true,
        ↓reduceIte,eq_slice _ _ _ _ hu.1, eq_slice _ _ _ _ hu.2]
      by_cases ha : y = u.1
      · subst y
        simp only [ite_true]
        rw [← hu.1, ← length_frame, List.drop_left, hu.1, ih _ ht]
        cases decAll (us.map pair) ys <;> rfl
      · by_cases hb : y = u.2
        · subst y
          simp only [ha, ite_false, ite_true]
          rw [← hu.2, ← length_frame, List.drop_left, hu.2, ih _ ht]
          cases decAll (us.map pair) ys <;> rfl
        · simp [ha,hb]

theorem scan_parses (n : ℕ) (us : List Pair) (Y bs : List Bool) (h : scan n us Y = some bs) :
    ∃ ys : List (List Bool), ys.length = us.length ∧ encodeTuple ys = Y := by
  induction us generalizing Y bs with
  | nil =>
    simp only [scan] at h
    split at h
    · exact ⟨[],rfl,by simpa [Prog.encodeTuple_nil]⟩
    · contradiction
  | cons u us ih =>
    have next (a : List Bool) (b : Bool) (ha : Y.take (2*n+1) = frame a)
        (hr : (scan n us (Y.drop (2*n+1))).map (b :: ·) = some bs) :
        ∃ ys : List (List Bool), ys.length = (u::us).length ∧ encodeTuple ys = Y := by
      cases hs : scan n us (Y.drop (2*n+1)) with
      | none => simp [hs] at hr
      | some bs' =>
        obtain ⟨ys,hl,he⟩ := ih _ _ hs
        exact ⟨a::ys, by simp [hl], by
          rw [Prog.encodeTuple_cons,he,← ha,List.take_append_drop]⟩
    simp only [scan] at h
    split at h
    · exact next _ _ (by assumption) h
    · split at h
      · exact next _ _ (by assumption) h
      · contradiction

theorem decodeFn_scan (p : Params) (n : ℕ) (us : List Pair) (Y : List Bool)
    (hu : us.length = p.outputs) (hg : good n us) :
    decodeFn p (encodeTuple (us.map pair)) Y =
      ((scan n us Y).map (true :: ·)).getD [] := by
  unfold decodeFn
  rw [decodeArgs_encodeTuple' _ (by simp [hu])]
  cases hY : decodeArgs p.outputs Y with
  | none =>
    cases hs : scan n us Y with
    | none => rfl
    | some bs =>
      obtain ⟨ys,hl,rfl⟩ := scan_parses _ _ _ _ hs
      rw [decodeArgs_encodeTuple' _ (hl.trans hu)] at hY
      contradiction
  | some ys =>
    obtain ⟨_,rfl⟩ := decodeArgs_some hY
    rw [scan_encoded _ _ _ hg]
    simp only [Option.getD_some]
    cases decAll (us.map pair) ys <;> rfl

end Foundations.Yao.DecodeScan
