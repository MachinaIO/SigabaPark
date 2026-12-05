import Definitions.Def_Foundations_Impl_Yao_Shift

/-!
# Yao's garbled circuits: the last hybrid does not depend on the input

In hybrid `W` (`W = n + 1 + s`, all wires switched; `Def_Foundations_Impl_Yao_Hybrid`) every mask
under an inactive key is a random function and every row using an inactive key carries no
plaintext. For two consistent assignments of wire values `v, v'` (the values of the circuit on two
inputs), the bijection `flipEquiv` of the randomness

  `r_w ↦ r_w ⊕ v_w ⊕ v'_w`,  `L w u ↦ L w (u ⊕ v_w ⊕ v'_w)`  (random functions unchanged)

maps the answer of hybrid `W` for `v'` to the answer for `v` (`hybView_flip`): the token of the
value `v'_w` under the new randomness is the token of `v_w` under the old one, and the row at the
types `(a, b)` is the same. This is the point-and-permute argument: the position of the active row
of each gate is `(v_A ⊕ r_A, v_B ⊕ r_B)`, uniform whatever the values. Hence (`hyb_last`)

  `hyb … v W = hyb … v' W`.
-/

namespace Foundations.Yao

open SigabaNeo Garbling Cslib

theorem tables_congr' (ι n : ℕ) (r r' : ℕ → Bool) (m m' : ℕ → Bool → List Bool → List Bool)
    (P P' : ℕ → Bool → List Bool) (d d' : ℕ → Bool → Bool) :
    ∀ (gs : GateList) (j : ℕ), (∀ k (hk : k < gs.length) (a b : Bool),
        row ι n (j + k) gs[k] r m P d a b = row ι n (j + k) gs[k] r' m' P' d' a b) →
      tables ι n r m P d j gs = tables ι n r' m' P' d' j gs
  | [], _, _ => rfl
  | g :: gs, j, h => by
    simp only [tables, table]
    have h0 := h 0 (by simp)
    simp only [Nat.add_zero, List.getElem_cons_zero] at h0
    rw [h0, h0, h0, h0, tables_congr' ι n r r' m m' P P' d d' gs (j + 1) (fun k hk a b => by
      have := h (k + 1) (by simpa using hk) a b
      rw [show j + (k + 1) = j + 1 + k by omega] at this
      simpa using this)]

section Flip

variable (p : Params) (ι κ : ℕ) (F : List Bool → List Bool → List Bool) (f : Circuit)
  (v v' : ℕ → Bool)

/-- The flip `x ↦ x ⊕ v_w ⊕ v'_w` on the bits and key indices of each wire. -/
def flipD (w : ℕ) : Bool := xor (v w) (v' w)

/-- **The flip of the randomness**, a bijection (an involution). -/
def flipEquiv : HR p ι κ ≃ HR p ι κ where
  toFun σ := (((fun w => xor (σ.1.1 w) (flipD v v' w)),
    (fun w u => σ.1.2 w (xor u (flipD v v' w)))), σ.2)
  invFun σ := (((fun w => xor (σ.1.1 w) (flipD v v' w)),
    (fun w u => σ.1.2 w (xor u (flipD v v' w)))), σ.2)
  left_inv σ := by simp
  right_inv σ := by simp

variable {p ι κ}

theorem rOf_flip (σ : HR p ι κ) {w : ℕ} (hw : w < nW p) :
    rOf (flipEquiv p ι κ v v' σ).1 w = xor (rOf σ.1 w) (flipD v v' w) := by
  simp [rOf, hw, flipEquiv]

theorem kOf_flip (σ : HR p ι κ) {w : ℕ} (hw : w < nW p) (u : Bool) :
    kOf (flipEquiv p ι κ v v' σ).1 w u = kOf σ.1 w (xor u (flipD v v' w)) := by
  simp [kOf, hw, flipEquiv]

theorem idl_flip {w : ℕ} (hw : w < nW p) (u : Bool) :
    idl v' (nW p) w (xor u (flipD v v' w)) = idl v (nW p) w u := by
  unfold idl flipD
  cases u <;> cases v w <;> cases v' w <;> simp [hw]

theorem maskH_flip (σ : HR p ι κ) {w : ℕ} (hw : w < nW p) (u : Bool) (z : List Bool) :
    maskH F v' (nW p) (flipEquiv p ι κ v v' σ) w (xor u (flipD v v' w)) z =
      maskH F v (nW p) σ w u z := by
  unfold maskH
  rw [idl_flip v v' hw, kOf_flip v v' σ hw]
  simp only [Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  rfl

theorem tok_flip (σ : HR p ι κ) {w : ℕ} (hw : w < nW p) :
    tokOf (rOf (flipEquiv p ι κ v v' σ).1) (kOf (flipEquiv p ι κ v v' σ).1) w (v' w) =
      tokOf (rOf σ.1) (kOf σ.1) w (v w) := by
  unfold tokOf
  rw [rOf_flip v v' σ hw, kOf_flip v v' σ hw]
  unfold flipD
  cases v w <;> cases v' w <;> simp

/-- **The flip maps hybrid `W` for `v'` to hybrid `W` for `v`**, pointwise. -/
theorem hybView_flip (hf : IsCircuit p f) (hv : Consistent p.inputs v 0 f.gates)
    (hv' : Consistent p.inputs v' 0 f.gates) (σ : HR p ι κ) :
    hybView p ι κ F f v' (nW p) (flipEquiv p ι κ v v' σ) = hybView p ι κ F f v (nW p) σ := by
  unfold hybView viewW
  have htab : tables ι p.inputs (rOf (flipEquiv p ι κ v v' σ).1)
      (maskH F v' (nW p) (flipEquiv p ι κ v v' σ))
      (tokOf (rOf (flipEquiv p ι κ v v' σ).1) (kOf (flipEquiv p ι κ v v' σ).1)) (idl v' (nW p)) 0
      f.gates =
      tables ι p.inputs (rOf σ.1) (maskH F v (nW p) σ) (tokOf (rOf σ.1) (kOf σ.1)) (idl v (nW p)) 0
        f.gates := by
    apply tables_congr'
    intro k hk a b
    simp only [Nat.zero_add]
    have hk' : k < p.gates := hf.1 ▸ hk
    have hA : rd p.inputs k f.gates[k].1 < nW p := by
      have := rd_lt p.inputs k f.gates[k].1; unfold nW; omega
    have hB : rd p.inputs k f.gates[k].2 < nW p := by
      have := rd_lt p.inputs k f.gates[k].2; unfold nW; omega
    have hC : p.inputs + 1 + k < nW p := by unfold nW; omega
    have hc := hv k hk
    have hc' := hv' k hk
    simp only [Nat.zero_add] at hc hc'
    unfold row
    rw [rOf_flip v v' σ hA, rOf_flip v v' σ hB]
    simp only [← Bool.xor_assoc]
    rw [idl_flip v v' hA, idl_flip v v' hB, maskH_flip F v v' σ hA, maskH_flip F v v' σ hB]
    generalize hu : xor a (rOf σ.1 (rd p.inputs k f.gates[k].1)) = u
    generalize hu' : xor b (rOf σ.1 (rd p.inputs k f.gates[k].2)) = u'
    by_cases hd : (idl v (nW p) (rd p.inputs k f.gates[k].1) u ||
        idl v (nW p) (rd p.inputs k f.gates[k].2) u') = true
    · rw [if_pos hd, if_pos hd]
    · rw [if_neg hd, if_neg hd]
      simp only [Bool.not_eq_true, Bool.or_eq_false_iff] at hd
      have e1 : u = v (rd p.inputs k f.gates[k].1) := by
        have := hd.1; unfold idl at this; simp only [decide_eq_false_iff_not, not_and] at this
        by_contra h; exact this h hA
      have e2 : u' = v (rd p.inputs k f.gates[k].2) := by
        have := hd.2; unfold idl at this; simp only [decide_eq_false_iff_not, not_and] at this
        by_contra h; exact this h hB
      have e3 : xor u (flipD v v' (rd p.inputs k f.gates[k].1)) = v' (rd p.inputs k f.gates[k].1) := by
        rw [e1]; unfold flipD; simp
      have e4 : xor u' (flipD v v' (rd p.inputs k f.gates[k].2)) = v' (rd p.inputs k f.gates[k].2) := by
        rw [e2]; unfold flipD; simp
      rw [e3, e4, e1, e2, ← hc, ← hc', tok_flip v v' σ hC]
  have hX : ((List.range (p.inputs + 1)).map fun w =>
      tokOf (rOf (flipEquiv p ι κ v v' σ).1) (kOf (flipEquiv p ι κ v v' σ).1) w (v' w)) =
      (List.range (p.inputs + 1)).map fun w => tokOf (rOf σ.1) (kOf σ.1) w (v w) := by
    apply List.map_congr_left
    intro w hw
    rw [List.mem_range] at hw
    exact tok_flip v v' σ (by unfold nW; omega)
  rw [htab, hX]

/-- **The last hybrid does not depend on the input.** -/
theorem hyb_last (hf : IsCircuit p f) (hv : Consistent p.inputs v 0 f.gates)
    (hv' : Consistent p.inputs v' 0 f.gates) :
    hyb p ι κ F f v (nW p) = hyb p ι κ F f v' (nW p) := by
  unfold hyb
  have : hybView p ι κ F f v (nW p) = hybView p ι κ F f v' (nW p) ∘ flipEquiv p ι κ v v' := by
    funext σ; exact (hybView_flip F f v v' hf hv hv' σ).symm
  rw [this, unif_map_equiv]

end Flip

end Foundations.Yao
