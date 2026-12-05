import Definitions.Def_Foundations_IdealCipherSearch

namespace Foundations.IdealCipherSearch

private abbrev E (q n : ℕ) := Fin q ↪ Fin n

private def trace {q n : ℕ} (xs : E q n) (p : Equiv.Perm (Fin n)) : E q n :=
  xs.trans p.toEmbedding

private noncomputable def shift {q n : ℕ} (a b : E q n) : Equiv.Perm (Fin n) :=
  (Equiv.Perm.exists_extending_pair a b a.injective b.injective).choose

private theorem shift_spec {q n : ℕ} (a b : E q n) (i : Fin q) :
    shift a b (a i) = b i :=
  (Equiv.Perm.exists_extending_pair a b a.injective b.injective).choose_spec i

private theorem match_spec {k q n : ℕ} (xs : E q n) (s : Sample k n) :
    ∃ j, guess xs s = some j ∧ trace xs (s.2 j) = trace xs (s.2 s.1) := by
  let p := fun j => decide ((fun i => s.2 j (xs i)) = (fun i => s.2 s.1 (xs i)))
  change ∃ j, (List.finRange k).find? p = some j ∧ _
  cases h : (List.finRange k).find? p with
  | none =>
    have hn := List.find?_eq_none.mp h s.1 (by simp)
    simp [p] at hn
  | some j =>
    refine ⟨j, rfl, ?_⟩
    have hj := List.find?_some h
    change decide (_ = _) = true at hj
    exact Function.Embedding.ext (congrFun (of_decide_eq_true hj))

/-- Replace the wrong key's outputs by a freely chosen injective transcript. The honest
key's permutation stays fixed and lets the inverse recover the relabeling. -/
private def plant {k q n : ℕ} (xs : E q n) (j : Fin k) (s : Sample k n) (u : E q n)
    (move : E q n → E q n → Equiv.Perm (Fin n)) : Sample k n :=
  (s.1, Function.update s.2 j ((s.2 j).trans (move (trace xs (s.2 s.1)) u)))

private noncomputable def restore {k q n : ℕ} (xs : E q n) (j : Fin k) (s : Sample k n) :
    Sample k n × E q n :=
  let u := trace xs (s.2 j)
  let t := trace xs (s.2 s.1)
  ((s.1, Function.update s.2 j ((s.2 j).trans (shift t u).symm)), u)

private theorem restore_plant {k q n : ℕ} (xs : E q n) (s : Sample k n) (j : Fin k)
    (hj : s.1 ≠ j) (hm : trace xs (s.2 j) = trace xs (s.2 s.1)) (u : E q n) :
    restore xs j (plant xs j s u shift) = (s,u) := by
  have htrace : trace xs ((s.2 j).trans (shift (trace xs (s.2 s.1)) u)) = u := by
    apply Function.Embedding.ext
    intro i
    change shift _ _ ((trace xs (s.2 j)) i) = _
    rw [hm, shift_spec]
  simp [restore, plant, Function.update_of_ne hj, htrace, Equiv.trans_assoc]

end Foundations.IdealCipherSearch

open Foundations.IdealCipherSearch

private theorem count_bound (k n q : ℕ) (xs : Fin q ↪ Fin n) :
    queryCounts k q = (q, k*q) ∧
    Fintype.card {s : Sample k n // guess xs s ≠ some s.1} * n.descFactorial q ≤
      k * Fintype.card (Sample k n) := by
  classical
  refine ⟨by simp [queryCounts], ?_⟩
  let B := {s : Sample k n // guess xs s ≠ some s.1}
  let key (b : B) := (match_spec xs b.val).choose
  let enc (v : B × E q n) := (key v.1, plant xs (key v.1) v.1.val v.2 shift)
  have hrec (v : B × E q n) : restore xs (enc v).1 (enc v).2 = (v.1.val, v.2) := by
    have h := (match_spec xs v.1.val).choose_spec
    apply restore_plant
    · intro he
      exact v.1.property (he ▸ h.1)
    · exact h.2
  have hinj : Function.Injective enc := by
    intro a b hab
    have e := congrArg (fun z => restore xs z.1 z.2) hab
    change restore xs (enc a).1 (enc a).2 = restore xs (enc b).1 (enc b).2 at e
    rw [hrec, hrec] at e
    exact Prod.ext (Subtype.ext (congrArg Prod.fst e)) (congrArg (fun z : Sample k n × E q n => z.2) e)
  have hc := Fintype.card_le_of_injective enc hinj
  simpa [B, E, Fintype.card_prod, Fintype.card_embedding_eq] using hc


theorem solution (k n q : ℕ) [NeZero k] (xs : Fin q ↪ Fin n) :
    Cslib.OracleComp.IsCostBounded standardCost (program (k := k) xs) q ∧
    Cslib.OracleComp.IsCostBounded idealCost (program (k := k) xs) (k*q) ∧
    queryCounts k q = (q, k*q) ∧
    Fintype.card {s : Sample k n // guess xs s ≠ some s.1} * n.descFactorial q ≤
      k * Fintype.card (Sample k n) ∧
    (q < n → failure (k := k) xs ≤ (k : ℝ) / (n - q : ℕ)^q) := by
  classical
  obtain ⟨hcost, hc⟩ := count_bound k n q xs
  refine ⟨(program_cost xs).1, (program_cost xs).2, hcost, hc, fun hq => ?_⟩
  have hsmall : (n-q)^q ≤ n.descFactorial q :=
    (Nat.pow_le_pow_left (by omega) q).trans (Nat.pow_sub_le_descFactorial n q)
  have h := (Nat.mul_le_mul_left _ hsmall).trans hc
  have hd : (0 : ℝ) < Fintype.card (Sample k n) := by exact_mod_cast Fintype.card_pos
  have hn : (0 : ℝ) < ((n-q : ℕ) : ℝ)^q := pow_pos (by exact_mod_cast Nat.sub_pos_of_lt hq) _
  simp only [Foundations.IdealCipherSearch.failure, program_run]
  rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
  apply (div_le_div_iff₀ hd hn).mpr
  rw [Fintype.card_subtype] at h
  norm_cast
  convert h using 1 <;> congr 2 <;> ext z <;> simp
