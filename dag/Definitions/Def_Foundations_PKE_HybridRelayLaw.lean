import Definitions.Def_Foundations_PKE_OneCCAtoCCA
import Definitions.Def_Foundations_ElGamal_Reduction

/-!
# History invariant for the single-challenge relay (Boneh–Shoup Theorem 12.1)

The relay keeps the list of all successful encryption replies. The challenger's
own history consists of exactly the entry at zero-based index `j`, when present.
The relay's decisions depend only on the former list and the public key.
-/

namespace Foundations.PKE.HybridRelay

open SigabaNeo Cslib

abbrev History := List (List Bool)

/-- The two histories at a hybrid boundary. -/
def histories (j : ℕ) (cs : History) : History × History :=
  (cs, cs[j]?.toList)

/-- Validate the pair before forwarding. An empty ciphertext can be a valid reply. -/
noncomputable def valid (p : Params) (q : List Bool) : Bool :=
  match decodeArgs 2 q with
  | some [l, r] => decide (IsMsg p l ∧ IsMsg p r ∧ l.length = r.length)
  | _ => false

theorem valid_eq (p : Params) (impl : Impl sig) (b : Bool) (pk q : List Bool) :
    valid p q = (encAnswer p impl b pk q).isSome := by
  unfold valid encAnswer
  split <;> simp_all only
  · split <;> simp_all
  · rfl

/-- A relay parameterized by the external oracle. Its private state is the full
history; only the external oracle can inspect or modify the second state. -/
noncomputable def handler {σ : Type} (p : Params) (impl : Impl sig) (pk : List Bool)
    (j : ℕ) (O : Fin 2 × List Bool → StateT σ PMF (List Bool)) :
    Fin 2 × List Bool → StateT (History × σ) PMF (List Bool) := fun q (cs, s) =>
  if q.1 = encOp then
    if cs.length = j then
      if valid p q.2 then (O q s).map fun x => (x.1, cs ++ [x.1], x.2)
      else PMF.pure ([], cs, s)
    else
      match encAnswer p impl (decide (cs.length < j)) pk q.2 with
      | some μ => μ.map fun c => (c, cs ++ [c], s)
      | none => PMF.pure ([], cs, s)
  else if q.2 ∈ cs then PMF.pure ([], cs, s)
  else (O q s).map fun x => (x.1, cs, x.2)

private theorem snoc_other (cs : History) (j : ℕ) (c : List Bool) (h : cs.length ≠ j) :
    (cs ++ [c])[j]? = cs[j]? := by
  by_cases hj : j < cs.length
  · exact List.getElem?_append_left hj
  · rw [List.getElem?_eq_none (l := cs ++ [c]) (by simp; omega),
        List.getElem?_eq_none (by omega)]

/-- One step, including malformed messages, ciphertext collisions and empty ciphertexts. -/
theorem step (p : Params) (impl : Impl sig) (pk sk : List Bool) (j : ℕ)
    (b : Bool) (q : Fin 2 × List Bool) (cs : History) :
    handler p impl pk j (ccaOracle p impl true b pk sk) q (histories j cs) =
      (hybOracle p impl (j + if b then 1 else 0) pk sk q cs).map
        fun x => (x.1, histories j x.2) := by
  unfold handler hybOracle histories
  by_cases he : q.1 = encOp
  · simp only [he, ite_true]
    by_cases hj : cs.length = j
    · subst j
      have hb : decide (cs.length < cs.length + (if b then 1 else 0)) = b := by
        cases b <;> simp
      simp only [hb, ite_true, List.getElem?_length, Option.toList_none, ccaOracle, he,
        ne_eq, not_true_eq_false, and_false, ite_false, valid_eq p impl b pk]
      cases h : encAnswer p impl b pk q.2 with
      | none => simp
      | some μ => simp [PMF.map_comp, Function.comp_def]
    · have hb : decide (cs.length < j + (if b then 1 else 0)) = decide (cs.length < j) := by
        cases b <;> simp
        omega
      simp only [hj, ite_false, hb]
      cases encAnswer p impl (decide (cs.length < j)) pk q.2 with
      | none => simp
      | some μ => simp [PMF.map_comp, Function.comp_def, snoc_other cs j _ hj]
  · simp only [he, ite_false]
    by_cases hm : q.2 ∈ cs
    · simp [hm]
    · have hout : q.2 ∉ cs[j]?.toList := by
        cases h : cs[j]? with
        | none => simp
        | some c =>
          have hc := List.mem_of_getElem? h
          simpa using (show q.2 ≠ c from fun e => hm (e ▸ hc))
      simp [hm, ccaOracle, he, hout, PMF.map_comp, Function.comp_def]

/-- A uniform answer-tape capacity. It also bounds the size of each history entry. -/
theorem reply_length (p : Params) (impl : Impl sig) (pk sk : List Bool) (j : ℕ)
    (q : Fin 2 × List Bool) (cs : History) (r : List Bool × History)
    (hr : r ∈ (hybOracle p impl j pk sk q cs).support) : r.1.length ≤ cost impl + 1 := by
  have hE : (impl.machine Alg.enc).time ≤ cost impl := by unfold cost; omega
  have hD : (impl.machine Alg.dec).time ≤ cost impl := by unfold cost; omega
  unfold hybOracle at hr
  split at hr
  · split at hr
    next μ hμ =>
      simp only [PMF.mem_support_map_iff] at hr
      obtain ⟨c, hc, rfl⟩ := hr
      unfold encAnswer at hμ
      split at hμ
      · split at hμ
        · cases hμ
          exact (ElGamalR.length_out1_le impl Alg.enc _ _ c hc).trans (by omega)
        · cases hμ
      · cases hμ
    next =>
      have he : r = ([], cs) := by simpa using hr
      simp [he]
  · split at hr
    · have he : r = ([], cs) := by simpa using hr
      simp [he]
    · rw [PMF.mem_support_map_iff] at hr
      obtain ⟨w, hw, rfl⟩ := hr
      have hl := ElGamalR.length_out1_le impl Alg.dec _ _ w hw
      change (encResult (decodeResult p w)).length ≤ cost impl + 1
      cases w with
      | nil => simp [decodeResult, encResult]
      | cons b m =>
        cases b
        · simp [decodeResult, encResult]
        · simp only [decodeResult]
          split
          · simpa [encResult] using hl.trans (hD.trans (Nat.le_succ _))
          · simp [encResult]

/-- Equality of complete adaptive runs, retaining the challenger's terminal state. -/
theorem run (p : Params) (impl : Impl sig) (pk sk : List Bool) (j : ℕ) (b : Bool)
    (A : Machine 2) (cs : History) :
    A.runWith (handler p impl pk j (ccaOracle p impl true b pk sk)) (view p pk) (histories j cs) =
      (A.runWith (hybOracle p impl (j + if b then 1 else 0) pk sk) (view p pk) cs).map
        fun x => (x.1, histories j x.2) :=
  OneShot.runWith_relabel _ _ _ (step p impl pk sk j b) _ cs

/-- To obtain the adjacent hybrid law it suffices to implement the handler for
keys in the support of key generation. The external machine retains only the
challenger's component of the terminal state. -/
theorem hybLaw_of_handler (p : Params) (impl : Impl sig) (j : ℕ) (A B : Machine 2)
    (h : ∀ b keys, keys ∈ (keyGen p impl).support →
      B.runWith (ccaOracle p impl true b keys.1 keys.2) (view p keys.1) [] =
        (A.runWith (handler p impl keys.1 j (ccaOracle p impl true b keys.1 keys.2))
          (view p keys.1) ([], [])).map fun x => (x.1, x.2.2)) :
    HybLaw p impl A j B := by
  intro b
  have he : ccaExp p impl true b B =
      (hybExp p impl (j + if b then 1 else 0) A).map
        (fun x => (x.1, (histories j x.2).2)) := by
    unfold ccaExp hybExp
    rw [PMF.map_bind]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun k hk => ?_
    rw [h b k hk]
    have h0 : histories j [] = ([], []) := by simp [histories]
    rw [← h0, run, PMF.map_comp]
    rfl
  rw [he, outputsOne, prob, PMF.toOuterMeasure_map_apply]
  rfl

end Foundations.PKE.HybridRelay
