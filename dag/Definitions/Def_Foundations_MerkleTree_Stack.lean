import Definitions.Def_Foundations_Impl_MerkleTree

/-!
# A stack interpreter for hash programs, and the Merkle tree computations as its programs

Boneh–Shoup (v0.6), Section 8.9 (pp. 320–324). The explicit machines of the Merkle tree scheme
(`Def_Foundations_MerkleTree_Loop*`) re-enter one copy of the hash machine `h` in a loop whose
glue interprets a **straight-line hash program**: a list of operations on a queue `Q` of given
words (items, siblings) and a stack `S` of computed digests. Each operation feeds exactly one
input `z` to `h` and pushes `h z`:

* `L` (`(false, false)`): `z := pop Q` (hash an item);
* `M` (`(false, true)`): `r := pop S`, `l := pop S`, `z := l ‖ r` (hash two children);
* `S b` (`(true, b)`): `s := pop Q`, `a := pop S`, `z := up b a s` (one step of a climb (8.16)).

`exec g ok ops Q S ri ro` runs the program, recording the inputs (`ri`) and the outputs (`ro`)
of `h`; it fails (`none`) when an operation finds too few words or an input `z` not accepted by
`ok` (in the machines: not of the lengths on which the hash machine is known).

## The programs

* `opsT d` (post-order over `2^d` leaves, `2^{d+1} − 1` hash calls): `opsT 0 = [L]`,
  `opsT (d+1) = opsT d ++ opsT d ++ [M]`. **`exec_opsT`**: from the queue `T ++ Q` it pushes
  `root g d T` and records the inputs `inT g d T` and the outputs `PO g d T` (post-order).
* `opsC j d = L :: S (bit 0 of j) :: … :: S (bit d−1 of j)` (`d + 1` calls): **`exec_opsC`**:
  from the queue `x :: ss ++ Q` it pushes `climb g j 0 (g x) ss` and records the inputs
  `x :: climbInputs g j 0 (g x) ss`.
* `pathPO d j L` selects the Merkle proof from the post-order list of the digests:
  **`pathPO_PO`**: `pathPO d j (PO g d T) = path g d T j`.

## The rounds

`AS` is the state of the loop between two rounds (`act` with the pending input `z`, or idle);
`disp` dispatches the next operation, `stepA g` hashes the pending input, pushes and records the
digest and dispatches the next operation. **`iter_stepA`**: if `exec` succeeds, every state before
the end is active with an accepted input, and after `|ops|` rounds the state is idle with the
result of `exec`.
-/

namespace Foundations.MerkleTree.MTS

open SigabaNeo

/-- One operation: `(false, false)` = `L`, `(false, true)` = `M`, `(true, b)` = `S b`. -/
abbrev Op := Bool × Bool

/-- **Fetch the next input of `h`** and the queue and stack left. -/
def fetch : Op → List (List Bool) → List (List Bool) →
    Option (List Bool × List (List Bool) × List (List Bool))
  | (false, false), x :: Q, S => some (x, Q, S)
  | (false, true), Q, r :: l :: S => some (l ++ r, Q, S)
  | (true, b), s :: Q, a :: S => some (up b a s, Q, S)
  | _, _, _ => none

/-- **The interpreter**: run the program, recording the inputs and outputs of `h`. -/
def exec (g : List Bool → List Bool) (ok : List Bool → Bool) :
    List Op → List (List Bool) → List (List Bool) → List (List Bool) → List (List Bool) →
      Option (List (List Bool) × List (List Bool) × List (List Bool) × List (List Bool))
  | [], Q, S, ri, ro => some (Q, S, ri, ro)
  | o :: os, Q, S, ri, ro =>
    match fetch o Q S with
    | some (z, Q', S') =>
      if ok z then exec g ok os Q' (g z :: S') (ri ++ [z]) (ro ++ [g z]) else none
    | none => none

/-! ### The tree program -/

/-- The post-order program over `2^d` leaves. -/
def opsT : ℕ → List Op
  | 0 => [(false, false)]
  | d + 1 => opsT d ++ opsT d ++ [(false, true)]

/-- The inputs of `h` in post-order. -/
def inT (g : List Bool → List Bool) : ℕ → List (List Bool) → List (List Bool)
  | 0, T => [T.getD 0 []]
  | d + 1, T => inT g d (T.take (2 ^ d)) ++ inT g d (T.drop (2 ^ d)) ++
      [root g d (T.take (2 ^ d)) ++ root g d (T.drop (2 ^ d))]

/-- The digests of the tree in post-order. -/
def PO (g : List Bool → List Bool) : ℕ → List (List Bool) → List (List Bool)
  | 0, T => [g (T.getD 0 [])]
  | d + 1, T => PO g d (T.take (2 ^ d)) ++ PO g d (T.drop (2 ^ d)) ++ [root g (d + 1) T]

theorem length_opsT : ∀ d, (opsT d).length = 2 ^ (d + 1) - 1
  | 0 => rfl
  | d + 1 => by
    simp only [opsT, List.length_append, length_opsT d, List.length_singleton]
    have : 1 ≤ 2 ^ (d + 1) := Nat.one_le_two_pow
    rw [pow_succ 2 (d + 1)]; omega

theorem length_PO (g : List Bool → List Bool) : ∀ d T, (PO g d T).length = 2 ^ (d + 1) - 1
  | 0, _ => rfl
  | d + 1, T => by
    simp only [PO, List.length_append, length_PO g d, List.length_singleton]
    have : 1 ≤ 2 ^ (d + 1) := Nat.one_le_two_pow
    rw [pow_succ 2 (d + 1)]; omega

theorem length_inT (g : List Bool → List Bool) : ∀ d T, (inT g d T).length = 2 ^ (d + 1) - 1
  | 0, _ => rfl
  | d + 1, T => by
    simp only [inT, List.length_append, length_inT g d, List.length_singleton]
    have : 1 ≤ 2 ^ (d + 1) := Nat.one_le_two_pow
    rw [pow_succ 2 (d + 1)]; omega

theorem getLastD_PO (g : List Bool → List Bool) : ∀ d T, (PO g d T).getLastD [] = root g d T
  | 0, _ => rfl
  | d + 1, T => by simp [PO]

section Lengths

variable (g : List Bool → List Bool) (a t : ℕ)
  (hf : ∀ w : List Bool, (w.length = a ∨ w.length = 2 * t) → (g w).length = t)

/-- The accepted inputs: items and pairs of digests. -/
def okL (a t : ℕ) (z : List Bool) : Bool := decide (z.length = a ∨ z.length = 2 * t)

include hf in
/-- **The tree program computes the Merkle tree hash.** -/
theorem exec_opsT : ∀ (d : ℕ) (T : List (List Bool)) (os : List Op) (Q S ri ro : List (List Bool)),
    T.length = 2 ^ d → (∀ x ∈ T, x.length = a) →
    exec g (okL a t) (opsT d ++ os) (T ++ Q) S ri ro =
      exec g (okL a t) os Q (root g d T :: S) (ri ++ inT g d T) (ro ++ PO g d T)
  | 0, T, os, Q, S, ri, ro, hl, hx => by
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp (by simpa using hl)
    have hok : okL a t x = true := by simp [okL, hx x (by simp)]
    simp [opsT, exec, fetch, hok, inT, PO, root]
  | d + 1, T, os, Q, S, ri, ro, hl, hx => by
    set A := T.take (2 ^ d)
    set B := T.drop (2 ^ d)
    have hA : A.length = 2 ^ d := by simp only [A, List.length_take, hl, pow_succ]; omega
    have hB : B.length = 2 ^ d := by simp only [B, List.length_drop, hl, pow_succ]; omega
    have hxA : ∀ x ∈ A, x.length = a := fun x hm => hx x (List.mem_of_mem_take hm)
    have hxB : ∀ x ∈ B, x.length = a := fun x hm => hx x (List.mem_of_mem_drop hm)
    have eT : T ++ Q = A ++ (B ++ Q) := by rw [← List.append_assoc, List.take_append_drop]
    have eO : opsT (d + 1) ++ os = opsT d ++ (opsT d ++ ((false, true) :: os)) := by
      simp [opsT]
    rw [eT, eO, exec_opsT d A _ _ _ _ _ hA hxA, exec_opsT d B _ _ _ _ _ hB hxB]
    have hrA := length_root g a t hf d A hA hxA
    have hrB := length_root g a t hf d B hB hxB
    have hok : okL a t (root g d A ++ root g d B) = true := by
      simp [okL, hrA, hrB]; omega
    simp only [exec, fetch, hok, ite_true, inT, PO, List.append_assoc]
    rfl

end Lengths

/-! ### The climb program -/

/-- The steps of a climb from height `l`. -/
def opsS (j : ℕ) : ℕ → ℕ → List Op
  | _, 0 => []
  | l, m + 1 => (true, j.testBit l) :: opsS j (l + 1) m

/-- The digests along a climb. -/
def climbOuts (g : List Bool → List Bool) (j : ℕ) :
    ℕ → List Bool → List (List Bool) → List (List Bool)
  | _, _, [] => []
  | l, z, s :: ss => g (up (j.testBit l) z s) :: climbOuts g j (l + 1) (g (up (j.testBit l) z s)) ss

/-- The climb program of leaf `j` in a tree of depth `d`. -/
def opsC (j d : ℕ) : List Op := (false, false) :: opsS j 0 d

theorem length_opsS (j : ℕ) : ∀ l m, (opsS j l m).length = m
  | _, 0 => rfl
  | l, m + 1 => by simp [opsS, length_opsS j (l + 1) m]

section Climb

variable (g : List Bool → List Bool) (a t : ℕ)
  (hf : ∀ w : List Bool, (w.length = a ∨ w.length = 2 * t) → (g w).length = t)

include hf in
theorem exec_opsS (j : ℕ) : ∀ (ss : List (List Bool)) (l : ℕ) (z : List Bool) (os : List Op)
    (Q S ri ro : List (List Bool)), z.length = t → (∀ s ∈ ss, s.length = t) →
    exec g (okL a t) (opsS j l ss.length ++ os) (ss ++ Q) (z :: S) ri ro =
      exec g (okL a t) os Q (climb g j l z ss :: S) (ri ++ climbInputs g j l z ss)
        (ro ++ climbOuts g j l z ss)
  | [], l, z, os, Q, S, ri, ro, _, _ => by simp [opsS, climb, climbInputs, climbOuts]
  | s :: ss, l, z, os, Q, S, ri, ro, hz, hs => by
    have hs1 : s.length = t := hs s (by simp)
    have hu : (up (j.testBit l) z s).length = 2 * t := by
      unfold up; split_ifs <;> simp [hz, hs1] <;> omega
    have hok : okL a t (up (j.testBit l) z s) = true := by simp [okL, hu]
    simp only [List.length_cons, opsS, List.cons_append, exec, fetch, hok, ite_true]
    rw [exec_opsS j ss (l + 1) _ os Q S _ _ (hf _ (Or.inr hu)) (fun s' h => hs s' (by simp [h]))]
    simp [climb, climbInputs, climbOuts, List.append_assoc]

include hf in
/-- **The climb program recomputes the verifier's climb.** -/
theorem exec_opsC (j : ℕ) (x : List Bool) (ss : List (List Bool)) (os : List Op)
    (Q S ri ro : List (List Bool)) (hx : x.length = a) (hs : ∀ s ∈ ss, s.length = t) :
    exec g (okL a t) (opsC j ss.length ++ os) (x :: ss ++ Q) S ri ro =
      exec g (okL a t) os Q (climb g j 0 (g x) ss :: S)
        (ri ++ (x :: climbInputs g j 0 (g x) ss)) (ro ++ (g x :: climbOuts g j 0 (g x) ss)) := by
  have hok : okL a t x = true := by simp [okL, hx]
  simp only [opsC, List.cons_append, exec, fetch, hok, ite_true]
  rw [exec_opsS g a t hf j ss 0 (g x) os Q S _ _ (hf x (Or.inl hx)) hs]
  simp [List.append_assoc]

end Climb

/-! ### Merkle proofs from the post-order digests -/

/-- The Merkle proof of leaf `j`, read off the post-order list of the digests. -/
def pathPO : ℕ → ℕ → List (List Bool) → List (List Bool)
  | 0, _, _ => []
  | d + 1, j, L =>
    if j < 2 ^ d then
      pathPO d j (L.take (2 ^ (d + 1) - 1)) ++
        [((L.drop (2 ^ (d + 1) - 1)).take (2 ^ (d + 1) - 1)).getLastD []]
    else
      pathPO d (j - 2 ^ d) ((L.drop (2 ^ (d + 1) - 1)).take (2 ^ (d + 1) - 1)) ++
        [(L.take (2 ^ (d + 1) - 1)).getLastD []]

/-- **The selection is the Merkle proof.** -/
theorem pathPO_PO (g : List Bool → List Bool) : ∀ (d j : ℕ) (T : List (List Bool)),
    pathPO d j (PO g d T) = path g d T j
  | 0, _, _ => rfl
  | d + 1, j, T => by
    have hA := length_PO g d (T.take (2 ^ d))
    have e1 : (PO g (d + 1) T).take (2 ^ (d + 1) - 1) = PO g d (T.take (2 ^ d)) := by
      simp only [PO, List.append_assoc]
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    have e2 : ((PO g (d + 1) T).drop (2 ^ (d + 1) - 1)).take (2 ^ (d + 1) - 1) =
        PO g d (T.drop (2 ^ d)) := by
      simp only [PO, List.append_assoc]
      rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega),
        List.nil_append, List.take_append_of_le_length (by rw [length_PO]),
        List.take_of_length_le (by rw [length_PO])]
    simp only [pathPO, e1, e2, path, getLastD_PO, pathPO_PO g d]

/-! ### The rounds of the loop -/

/-- The state of the loop between two rounds. -/
structure AS where
  /-- Whether an input of `h` is pending. -/
  act : Bool
  /-- The pending input. -/
  z : List Bool
  /-- The queue. -/
  Q : List (List Bool)
  /-- The stack. -/
  S : List (List Bool)
  /-- The operations left. -/
  ops : List Op
  /-- The recorded inputs. -/
  ri : List (List Bool)
  /-- The recorded outputs. -/
  ro : List (List Bool)

/-- **Dispatch** the next operation (idle when none is left or it cannot be fetched). -/
def disp (Q S : List (List Bool)) (ops : List Op) (ri ro : List (List Bool)) : AS :=
  match ops with
  | [] => ⟨false, [], Q, S, [], ri, ro⟩
  | o :: os =>
    match fetch o Q S with
    | some (z, Q', S') => ⟨true, z, Q', S', os, ri ++ [z], ro⟩
    | none => ⟨false, [], Q, S, [], ri, ro⟩

/-- **One round**: hash the pending input, push and record the digest, dispatch. -/
def stepA (g : List Bool → List Bool) (A : AS) : AS :=
  if A.act then disp A.Q (g A.z :: A.S) A.ops A.ri (A.ro ++ [g A.z]) else A

/-- **The rounds follow the interpreter.** -/
theorem iter_stepA (g : List Bool → List Bool) (ok : List Bool → Bool) :
    ∀ (ops : List Op) (Q S ri ro Qf Sf rif rof : List (List Bool)),
    exec g ok ops Q S ri ro = some (Qf, Sf, rif, rof) →
    (∀ i < ops.length, ((stepA g)^[i] (disp Q S ops ri ro)).act = true ∧
        ok ((stepA g)^[i] (disp Q S ops ri ro)).z = true) ∧
      (stepA g)^[ops.length] (disp Q S ops ri ro) = ⟨false, [], Qf, Sf, [], rif, rof⟩
  | [], Q, S, ri, ro, Qf, Sf, rif, rof, h => by
    simp only [exec, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    exact ⟨fun i hi => absurd hi (by simp), rfl⟩
  | o :: os, Q, S, ri, ro, Qf, Sf, rif, rof, h => by
    simp only [exec] at h
    split at h
    · next z Q' S' hfe =>
      split_ifs at h with hok
      have ih := iter_stepA g ok os Q' (g z :: S') (ri ++ [z]) (ro ++ [g z]) Qf Sf rif rof h
      have hd : disp Q S (o :: os) ri ro = ⟨true, z, Q', S', os, ri ++ [z], ro⟩ := by
        simp [disp, hfe]
      have hs : stepA g (disp Q S (o :: os) ri ro) =
          disp Q' (g z :: S') os (ri ++ [z]) (ro ++ [g z]) := by
        rw [hd]; rfl
      refine ⟨fun i hi => ?_, ?_⟩
      · rcases i with _ | i
        · rw [hd]; exact ⟨rfl, hok⟩
        · rw [Function.iterate_succ_apply, hs]
          exact ih.1 i (by simpa using hi)
      · rw [List.length_cons, Function.iterate_succ_apply, hs]
        exact ih.2
    · simp at h

end Foundations.MerkleTree.MTS
