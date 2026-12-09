import Definitions.Def_Foundations_Impl_Yao_Secure
import Definitions.Def_Foundations_PRFMAC_Machines
import SigabaNeoStd.Machines.Gates

/-!
# Bounded reads for the Yao hybrid reduction

The reduction law quantifies over oracles returning words of arbitrary length.
In the hybrid answer, keeping at most κ + 1 bits of each mask gives exactly
the same tables. This includes dropped rows and circuits with repeated gate IDs.
-/

namespace Foundations.Yao

open SigabaNeo Garbling

private theorem xorW_take (a b : List Bool) (n : ℕ) :
    xorW (a.take n) (b.take n) = (xorW a b).take n := List.take_zipWith.symm

private theorem xorW_take_left (a b : List Bool) (l : ℕ) (hb : b.length ≤ l) :
    xorW (a.take l) b = xorW a b := by
  conv_lhs => rhs; rw [← List.take_of_length_le hb]
  rw [xorW_take, List.take_of_length_le]
  exact (length_xorW a b).le.trans ((min_le_right _ _).trans hb)

private theorem row_take (n j ι l : ℕ) (g : ℕ × ℕ) (r : ℕ → Bool)
    (m : ℕ → Bool → List Bool → List Bool) (P : ℕ → Bool → List Bool) (d : ℕ → Bool → Bool)
    (hp : ∀ w u, (P w u).length ≤ l) (hd : ∀ w u z, d w u = true → (m w u z).length ≤ l)
    (a b : Bool) :
    row ι n j g r (fun w u z => (m w u z).take l) P d a b = row ι n j g r m P d a b := by
  unfold row
  dsimp only
  split
  next h =>
    rw [xorW_take, List.take_of_length_le]
    rw [length_xorW]
    rcases Bool.or_eq_true_iff.mp h with h | h
    · exact (min_le_left _ _).trans (hd _ _ _ h)
    · exact (min_le_right _ _).trans (hd _ _ _ h)
  next =>
    rw [xorW_take]
    exact xorW_take_left _ _ _ (hp _ _)

/-- Clipping the full mask computation bounds both PRF and host-oracle reads, with no
well-formedness hypothesis on either function. -/
theorem stepView_take_masks (p : Params) (ι κ : ℕ) (F : List Bool → List Bool → List Bool)
    (f : Circuit) (v : ℕ → Bool) (i : ℕ) (h : List Bool → List Bool) (σ : HR p ι κ) :
    viewW p ι f v (rOf σ.1) (kOf σ.1)
      (fun w u z => (maskS F v i h σ w u z).take (κ + 1)) (idl v i) =
        stepView p ι κ F f v i h σ := by
  unfold stepView viewW
  congr 2
  apply congrArg (garbledF f)
  apply tables_congr
  intro k hk a b
  apply row_take
  · intro w u
    unfold tokOf kOf
    split <;> simp
  · intro w u z hd
    have hw : w < i := ((decide_eq_true_iff.mp hd : u ≠ v w ∧ w < i)).2
    simp [maskS, Nat.ne_of_lt hw, maskH, hd, length_rfW]



/-- Encoded length bound for a two-field tuple. -/
private theorem pair_length (a b : List Bool) :
    (encodeTuple [a,b]).length = 2 * a.length + 2 * b.length + 2 := by
  simp [Glue.length_encodeTuple]
  omega

private theorem table_bound (n j ι κ : ℕ) (g : ℕ × ℕ) (r : ℕ → Bool)
    (m : ℕ → Bool → List Bool → List Bool) (P : ℕ → Bool → List Bool) (d : ℕ → Bool → Bool) :
    (table ι n j g r (fun w u z => (m w u z).take (κ + 1)) P d).length ≤
      4 * (2 * (κ + 1) + 1) := by
  have hr (a b : Bool) :
      (row ι n j g r (fun w u z => (m w u z).take (κ + 1)) P d a b).length ≤ κ + 1 := by
    unfold row
    split <;> simp only [length_xorW, List.length_take] <;> omega
  unfold table
  apply Glue.length_encodeTuple_le
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl <;> exact hr _ _

private theorem tables_bound (n ι κ : ℕ) (r : ℕ → Bool)
    (m : ℕ → Bool → List Bool → List Bool) (P : ℕ → Bool → List Bool) (d : ℕ → Bool → Bool)
    (gs : GateList) (j : ℕ) :
    ∀ t ∈ tables ι n r (fun w u z => (m w u z).take (κ + 1)) P d j gs,
      t.length ≤ 4 * (2 * (κ + 1) + 1) := by
  induction gs generalizing j with
  | nil => simp [tables]
  | cons g gs ih =>
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · apply table_bound
    · exact ih _ _ ht

/-- A polynomial bound for a one-shot reply, including the circuit, all tables, and input tokens. -/
def stepReplyBound (p : Params) (κ : ℕ) : ℕ :=
  let circuit := 2 * (p.gates * (6 * nW p + 3)) + 2 * (p.outputs * (2 * nW p + 1)) + 2
  let tabs := p.gates * (2 * (4 * (2 * (κ + 1) + 1)) + 1)
  let tokens := (p.inputs + 1) * (2 * (κ + 1) + 1)
  2 * (2 * circuit + 2 * tabs + 2) + 2 * tokens + 2

theorem stepView_length_le (p : Params) (ι κ : ℕ) (F : List Bool → List Bool → List Bool)
    (f : Circuit) (hf : IsCircuit p f) (v : ℕ → Bool) (i : ℕ) (h : List Bool → List Bool)
    (σ : HR p ι κ) : (stepView p ι κ F f v i h σ).length ≤ stepReplyBound p κ := by
  rcases hf with ⟨hgs,hg,hos,ho⟩
  have hglen := length_encGates_le (m := nW p) f.gates
    (fun g hmem => ⟨(hg g hmem).1.le, (hg g hmem).2.le⟩)
  rw [hgs] at hglen
  have holen := Glue.length_encodeTuple_le (f.outs.map unary) (nW p) (by
    intro x hx
    obtain ⟨o, hom, rfl⟩ := List.mem_map.mp hx
    simpa [unary] using (ho o hom).le)
  simp only [List.length_map, hos] at holen
  have hcir : (encCircuit f).length ≤ 2 * (p.gates * (6 * nW p + 3)) +
      2 * (p.outputs * (2 * nW p + 1)) + 2 := by
    change (encodeTuple [encGates f.gates, encodeTuple (f.outs.map unary)]).length ≤ _
    rw [pair_length]
    omega
  rw [← stepView_take_masks]
  unfold viewW garbledF stepReplyBound
  simp only [pair_length]
  have htab := Glue.length_encodeTuple_le _ _ (tables_bound p.inputs ι κ (rOf σ.1)
    (maskS F v i h σ) (tokOf (rOf σ.1) (kOf σ.1)) (idl v i) f.gates 0)
  rw [length_tables, hgs] at htab
  have htok := Glue.length_encodeTuple_le ((List.range (p.inputs + 1)).map
    fun w => tokOf (rOf σ.1) (kOf σ.1) w (v w)) (κ + 1) (by
      intro x hx
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hx
      unfold tokOf kOf
      split <;> simp)
  simp only [List.length_map, List.length_range] at htok
  omega

theorem stepAns_length_le (p : Params) (ι κ : ℕ) (F : List Bool → List Bool → List Bool)
    (f : Circuit) (hf : IsCircuit p f) (v : ℕ → Bool) (i : ℕ) (h : List Bool → List Bool)
    (y : List Bool) (hy : y ∈ (stepAns p ι κ F f v i h).support) :
    y.length ≤ stepReplyBound p κ := by
  rw [stepAns, PMF.mem_support_map_iff] at hy
  obtain ⟨σ, _, rfl⟩ := hy
  exact stepView_length_le p ι κ F f hf v i h σ

/-- The reply-length invariant for a forwarding handler, on every query and state. -/
theorem oneShot_step_length_le (p : Params) (ι κ : ℕ) (F : List Bool → List Bool → List Bool)
    (i : ℕ) (h : List Bool → List Bool) (b done : Bool) (q : Fin 1 × List Bool)
    (r : List Bool × Bool)
    (hr : r ∈ (oneShot p (fun f x => stepAns p ι κ F f (val f x) i h) b q done).support) :
    r.1.length ≤ stepReplyBound p κ := by
  unfold oneShot at hr
  split at hr
  · have he : r = ([], done) := by simpa using hr
    simp [he]
  · split at hr
    · split at hr
      · split at hr
        · rename_i hv
          rw [PMF.mem_support_map_iff] at hr
          obtain ⟨y, hy, rfl⟩ := hr
          exact stepAns_length_le _ _ _ _ _ hv.1 _ _ _ _ hy
        · have he : r = ([], done) := by simpa using hr
          simp [he]
      · have he : r = ([], done) := by simpa using hr
        simp [he]
    · have he : r = ([], done) := by simpa using hr
      simp [he]

end Foundations.Yao
