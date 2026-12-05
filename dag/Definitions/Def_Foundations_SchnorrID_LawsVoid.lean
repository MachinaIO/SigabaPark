import Definitions.Def_Foundations_Impl_SchnorrID
import Definitions.Def_Foundations_MachineLoop

/-!
# The output laws `SchnorrID.Laws` are unsatisfiable

`Def_Foundations_Impl_SchnorrID` asks of the verifier's first step `V₁` (field `Laws.verify1`)
that, for **every** commitment word `u`,
`ID.verify1 p impl vk u = (uniformWord ℓ).map fun c => (c, vstOf u c)`, where
`vstOf u c = encodeTuple [u, c]` contains `u`. A `Machine` runs with a fixed clock `time`, and
its output is at most `time` bits long (`MLoop.length_le_time_of_mem_run`); every variable decoded
from an output is at most as long as the output. So `V₁` cannot output `vstOf u c` once
`|u| ≥ time`: **no implementation satisfies `Laws`** (`not_laws`).

Consequences.

* `Foundations.SchnorrID.machines_exist` is false (for every valid `P` with `2^ℓ ≤ q` it asks
  for an implementation with `Laws`); `exists_valid` gives one such `P` (`p = 5, q = 2, g = 4`).
* The law-level results stated under the hypothesis `Laws` (`rewinding_bound`, `spec_of_laws`,
  `spec_eav_of_laws`, and the open nodes `rewind_machine`, `sim_wrapper`) hold vacuously and do
  not certify any implementation.

A satisfiable version stores only a commitment of the right length in the verifier's state
(`vstOf (cutW P u) c`, `cutW P u = u` if `|u| = ⌊log₂ p⌋ + 1`, else `[]`): the decision is
unchanged, since `Acc` already rejects commitments of another length (`acc_cutW`).
-/

namespace Foundations
namespace SchnorrID

open SigabaNeo DLog NumberKit Schnorr

theorem length_lt_encodeTuple_pair (u c : List Bool) : u.length < (encodeTuple [u, c]).length := by
  rw [Tape.Prog.encodeTuple_cons, List.length_append, Tape.Prog.length_frame]
  omega

theorem length_le_encodeTuple_of_mem {x : List Bool} :
    ∀ {xs : List (List Bool)}, x ∈ xs → x.length ≤ (encodeTuple xs).length
  | [], h => by simp at h
  | a :: xs, h => by
    rw [Tape.Prog.encodeTuple_cons, List.length_append, Tape.Prog.length_frame]
    rcases List.mem_cons.mp h with rfl | hm
    · omega
    · have := length_le_encodeTuple_of_mem hm; omega

/-- Every variable decoded from a word is at most as long as the word. -/
theorem length_getD_decodeTuple_le (n i : ℕ) (w : List Bool) :
    ((decodeTuple n w).getD i []).length ≤ w.length := by
  unfold decodeTuple
  split_ifs with h
  · obtain ⟨-, hw⟩ := Classical.choose_spec h
    rw [List.getD_eq_getElem?_getD]
    cases hx : (Classical.choose h)[i]? with
    | none => simp
    | some x =>
      rw [Option.getD_some, ← hw]
      exact length_le_encodeTuple_of_mem (List.mem_of_getElem? hx)
  · simp [List.getD_eq_getElem?_getD]

/-- **No implementation satisfies `Laws`**: `V₁` would have to copy commitments longer than its
clock into its output. -/
theorem not_laws (P : ZpParams) (p : ID.Params) (ℓ t : ℕ) (impl : Impl ID.sig) :
    ¬ Laws P p ℓ t impl := by
  intro hl
  set M := impl.machine ID.Alg.verify1
  set u : List Bool := List.replicate (M.time + 1) false
  obtain ⟨c, hc⟩ := (uniformWord ℓ).support_nonempty
  have hmem : (c, vstOf u c) ∈ (ID.verify1 p impl [] u).support := by
    rw [hl.verify1, PMF.support_map]
    exact ⟨c, hc, rfl⟩
  rw [ID.verify1, out2, Impl.run, PMF.map_comp, PMF.support_map] at hmem
  obtain ⟨w, hw, hweq⟩ := hmem
  have hwl := MLoop.length_le_time_of_mem_run M _ w hw
  have h2 := congrArg Prod.snd hweq
  simp only [Function.comp] at h2
  have h3 := length_getD_decodeTuple_le (ID.sig ID.Alg.verify1).outputs.length 1 w
  rw [h2] at h3
  have h4 := length_lt_encodeTuple_pair u c
  have h5 : u.length = M.time + 1 := List.length_replicate
  rw [vstOf] at h3
  omega

/-- A valid group description with `2 ≤ q` (`p = 5`, `q = 2`, `g = 4`). -/
def tinyP : ZpParams := { p := 5, q := 2, g := 4 }

theorem tinyP_valid : tinyP.Valid := by
  exact ⟨Nat.prime_five, Nat.prime_two, by decide, by decide, by decide⟩

theorem exists_valid : ∃ P : ZpParams, P.Valid ∧ 2 ^ 1 ≤ P.q :=
  ⟨tinyP, tinyP_valid, by decide⟩

/-! ### The repair: cutting the commitment -/

/-- The commitment stored by a satisfiable `V₁`: `u` if it has the length of a group element,
otherwise the empty word. -/
def cutW (P : ZpParams) (u : List Bool) : List Bool := if u.length = P.width then u else []

theorem acc_cutW (P : ZpParams) (y : ℕ) (u c z : List Bool) :
    Acc P y (cutW P u) c z ↔ Acc P y u c z := by
  unfold cutW
  split_ifs with h
  · rfl
  · have hg : ∀ b, (grp P b).length = P.width := fun b => by simp [grp, bitsLE]
    constructor
    · rintro ⟨a, b, -, -, -, hb, -⟩
      have := hg b
      rw [← hb] at this
      simp [ZpParams.width] at this
    · rintro ⟨a, b, -, -, -, hb, -⟩
      exact absurd (by rw [hb]; exact hg b) h

end SchnorrID
end Foundations
