import Definitions.Def_Foundations_MachineKit
import Definitions.Def_Foundations_Game
import SigabaNeoStd.Machines.Prog.AppendW
import SigabaNeoStd.Machines.Prog.UBP
import SigabaNeoStd.Machines.Compose.Cost
import Cslib.Probability.PMF

/-!
# A kit for number-theoretic constructions: reformatting machines, sampling, reductions

Generic pieces for implementing the number-theoretic constructions of Boneh–Shoup (Diffie–Hellman,
Section 10.4; RSA, Section 10.3) and for proving their security by a **reformatting reduction**:
the adversary against the construction is turned into an attacker on the assumption by a machine
that only rewrites the assumption's instance into the construction's view. Nothing here is
specific to a construction.

## Straight-line word programs (`Prog k`), with uniform bounds

* `emitW o C`: append the constant word `C` to tape `o` (`run_emitW`);
* `dropN x n`: drop the first `n` bits of tape `x` (`run_dropN`);
* `moveN o x n`: move the first `n` bits of `x` to the end of `o` (`run_moveN`);
* `frameMoveN o x n`: the same, writing each moved bit `b` as `true, b` — the body of the frame
  `MultiTapeTM.frame` of `encodeTuple` (`run_frameMoveN`).

All are unrolled sequences of primitives, coin-free and well formed. `PB p N` says that `p` costs at
most as much as `N` primitives: from tapes at most `M` long it takes at most `N (2M + 2N + 5)` steps
and leaves the tapes at most `M + N` long (`PB.seq`, `pb_prim`).

## Machines of straight-line programs

`progMachine p n N`: the machine of the program `p` (input on tape `0`, output on tape `1`) with the
closed-form clock `progClock n N = (2n + 2) + N (2n + 2N + 5) + (2(n + N) + 2)`. On inputs at most
`n` long it outputs the point mass at the run of `p` (`run_progMachine`); its cost is
`progClock n N + descLen` (`cost_progMachine`).

## Reductions between search games

* `winBits_of_reduction`: if an adversary `A` of cost `c_A ≥ 1` wins with probability
  `adv ≤ c · gain + δ`, where `gain` is the success probability of an attacker `B` with
  `cost B ≤ F · c_A` on a problem with `k` bits, then `A` meets `λ` bits as soon as
  `2^λ (c F + 2^k δ) ≤ 2^k`, that is `λ ≤ k − log₂(c F + 2^k δ)`.
* `Dominated μ ν c δ`: `μ ≤ c · ν + e` pointwise for some defect `e` of total mass at most `δ`. A
  sampler that cannot produce the assumption's law exactly (a clocked fair-coin machine only makes
  dyadic probabilities) is related to it this way; `tsum_mul_le_of_dominated` transfers every
  `[0, 1]`-valued expectation.
* `tsum_bind_mul`, `tsum_map_mul`: expectations over `bind` and `map`.

## Sampling `Z_q` with fair coins

`expSampler q t`: `r ← {0, …, 2^t − 1}` uniformly (the `t` fair coins), output `r mod q`.
`expSampler_le`: for `q ≥ 1` its law is at most `(1 + q / 2^t)` times the uniform law on `Z_q`,
pointwise (`expSampler_dominated`). It is not exactly uniform unless `q ∣ 2^t`.

## Not here

Machine-level modular multiplication and square-and-multiply exponentiation. The library has
fixed-width addition, subtraction, comparison and multiplication mod `2^K` (`Prog.addP`, `subP`,
`ltP`, `mulP` of `SigabaNeoStd.Machines.Prog.Words`) but no reduction mod `p`; the specifications
they would implement are `DLog.powMod` (`powMod_eq : powMod b e m = b ^ e % m`, in
`Def_Foundations_DLog_Group`).
-/

namespace Foundations.NumberKit

open SigabaNeo SigabaNeo.Tape Cslib Turing
open scoped ENNReal

variable {k : ℕ}

/-! ### Straight-line word programs -/

/-- Append the constant word `C` to tape `o`. -/
def emitW (o : Fin k) : List Bool → Prog k
  | [] => Prog.nop o
  | b :: bs => .seq (.prim (.snoc o b)) (emitW o bs)

/-- Drop the first `n` bits of tape `x`. -/
def dropN (x : Fin k) : ℕ → Prog k
  | 0 => Prog.nop x
  | n + 1 => .seq (.prim (.tail x)) (dropN x n)

/-- Move the first `n` bits of tape `x` to the end of tape `o`. -/
def moveN (o x : Fin k) : ℕ → Prog k
  | 0 => Prog.nop o
  | n + 1 => .seq (.prim (.snocHead o x)) (.seq (.prim (.tail x)) (moveN o x n))

/-- Move the first `n` bits of tape `x` to the end of tape `o`, each bit `b` written `true, b`. -/
def frameMoveN (o x : Fin k) : ℕ → Prog k
  | 0 => Prog.nop o
  | n + 1 =>
    .seq (.prim (.snoc o true)) (.seq (.prim (.snocHead o x)) (.seq (.prim (.tail x))
      (frameMoveN o x n)))

theorem run_emitW (o : Fin k) : ∀ (C : List Bool) (s : Store k),
    Prog.run (emitW o C) s = Function.update s o (s o ++ C)
  | [], s => by simp [emitW]
  | b :: bs, s => by
    rw [emitW, Prog.run_seq, Prog.run_prim, run_emitW o bs]
    simp [Prim.apply]

theorem run_dropN (x : Fin k) : ∀ (n : ℕ) (s : Store k),
    Prog.run (dropN x n) s = Function.update s x ((s x).drop n)
  | 0, s => by simp [dropN]
  | n + 1, s => by
    rw [dropN, Prog.run_seq, Prog.run_prim, run_dropN x n]
    simp only [Prim.apply, Function.update_self, Function.update_idem]
    congr 1
    cases s x <;> simp

theorem take_succ_eq (l : List Bool) (n : ℕ) : l.take (n + 1) = l.take 1 ++ l.tail.take n := by
  cases l <;> simp

theorem run_moveN {o x : Fin k} (hox : o ≠ x) : ∀ (n : ℕ) (s : Store k),
    Prog.run (moveN o x n) s =
      Function.update (Function.update s o (s o ++ (s x).take n)) x ((s x).drop n)
  | 0, s => by
    simp [moveN]
  | n + 1, s => by
    rw [moveN, Prog.run_seq, Prog.run_prim, Prog.run_seq, Prog.run_prim, run_moveN hox n]
    funext i
    by_cases hi : i = x
    · subst hi
      simp only [Prim.apply, Function.update_self, Function.update_of_ne hox.symm]
      cases s i <;> simp
    · by_cases ho : i = o
      · subst ho
        simp only [Prim.apply, Function.update_self, Function.update_of_ne hox,
          Function.update_of_ne hox.symm]
        cases s x <;> simp
      · simp only [Prim.apply, Function.update_of_ne hi, Function.update_of_ne ho]

/-- The frame body of a word: each bit `b` written `true, b`. -/
def frameBody (u : List Bool) : List Bool := u.flatMap fun b => [true, b]

theorem frame_eq (u : List Bool) : MultiTapeTM.frame u = frameBody u ++ [false] := rfl

theorem run_frameMoveN {o x : Fin k} (hox : o ≠ x) : ∀ (n : ℕ) (s : Store k),
    n ≤ (s x).length →
    Prog.run (frameMoveN o x n) s =
      Function.update (Function.update s o (s o ++ frameBody ((s x).take n))) x ((s x).drop n)
  | 0, s, _ => by
    simp [frameMoveN, frameBody]
  | n + 1, s, hn => by
    obtain ⟨b, t, hbt⟩ : ∃ b t, s x = b :: t := by
      cases h : s x with
      | nil => rw [h] at hn; simp at hn
      | cons b t => exact ⟨b, t, rfl⟩
    rw [frameMoveN, Prog.run_seq, Prog.run_prim, Prog.run_seq, Prog.run_prim, Prog.run_seq,
      Prog.run_prim, run_frameMoveN hox n _ (by simp [Prim.apply, hox.symm, hbt] at hn ⊢; omega)]
    funext i
    by_cases hi : i = x
    · subst hi; simp [Prim.apply, hox.symm, hbt]
    · by_cases ho : i = o
      · subst ho
        simp [Prim.apply, hox, hox.symm, hbt, frameBody, List.append_assoc]
      · simp [Prim.apply, hi, ho]

theorem coinFree_emitW (o : Fin k) : ∀ C, (emitW o C).CoinFree
  | [] => rfl
  | _ :: bs => by simpa [Prog.CoinFree, emitW, Prog.coinFreeB] using coinFree_emitW o bs

theorem coinFree_dropN (x : Fin k) : ∀ n, (dropN x n).CoinFree
  | 0 => rfl
  | n + 1 => by simpa [Prog.CoinFree, dropN, Prog.coinFreeB] using coinFree_dropN x n

theorem coinFree_moveN (o x : Fin k) : ∀ n, (moveN o x n).CoinFree
  | 0 => rfl
  | n + 1 => by simpa [Prog.CoinFree, moveN, Prog.coinFreeB] using coinFree_moveN o x n

theorem coinFree_frameMoveN (o x : Fin k) : ∀ n, (frameMoveN o x n).CoinFree
  | 0 => rfl
  | n + 1 => by simpa [Prog.CoinFree, frameMoveN, Prog.coinFreeB] using coinFree_frameMoveN o x n

theorem wf_emitW (o : Fin k) : ∀ C, (emitW o C).WF
  | [] => trivial
  | _ :: bs => ⟨trivial, wf_emitW o bs⟩

theorem wf_dropN (x : Fin k) : ∀ n, (dropN x n).WF
  | 0 => trivial
  | n + 1 => ⟨trivial, wf_dropN x n⟩

theorem wf_moveN (o x : Fin k) : ∀ n, (moveN o x n).WF
  | 0 => trivial
  | n + 1 => ⟨trivial, trivial, wf_moveN o x n⟩

theorem wf_frameMoveN (o x : Fin k) : ∀ n, (frameMoveN o x n).WF
  | 0 => trivial
  | n + 1 => ⟨trivial, trivial, trivial, wf_frameMoveN o x n⟩

/-! ### Uniform bounds counted in primitives -/

/-- The time of `N` primitives from tapes at most `M` long: `N (2M + 2N + 5)`. -/
def primTime (N M : ℕ) : ℕ := N * (2 * M + 2 * N + 5)

/-- `p` costs at most as much as `N` primitives: from tapes at most `M` long it takes at most
`primTime N M` steps and leaves every tape at most `M + N` long. -/
def PB (p : Prog k) (N : ℕ) : Prop := ∀ M, Prog.UBP p M (primTime N M) (M + N)

theorem pb_prim (a : Prim k) : PB (.prim a) 1 := fun M =>
  (Prog.ubp_prim a M).mono (by unfold primTime; omega) le_rfl

theorem pb_nop (i : Fin k) : PB (Prog.nop i) 1 := pb_prim _

theorem PB.seq {p q : Prog k} {N₁ N₂ : ℕ} (hp : PB p N₁) (hq : PB q N₂) :
    PB (.seq p q) (N₁ + N₂) := fun M => by
  have h := (hp M).seq (hq (M + N₁))
  refine h.mono ?_ (by omega)
  unfold primTime
  nlinarith

theorem pb_emitW (o : Fin k) : ∀ C : List Bool, PB (emitW o C) (C.length + 1)
  | [] => pb_nop o
  | b :: bs => by
    have h := (pb_prim (.snoc o b)).seq (pb_emitW o bs)
    simpa [emitW, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h

theorem pb_dropN (x : Fin k) : ∀ n, PB (dropN x n) (n + 1)
  | 0 => pb_nop x
  | n + 1 => by
    have h := (pb_prim (.tail x)).seq (pb_dropN x n)
    simpa [dropN, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h

theorem pb_moveN (o x : Fin k) : ∀ n, PB (moveN o x n) (2 * n + 1)
  | 0 => pb_nop o
  | n + 1 => by
    have h := (pb_prim (.snocHead o x)).seq ((pb_prim (.tail x)).seq (pb_moveN o x n))
    have e : 1 + (1 + (2 * n + 1)) = 2 * (n + 1) + 1 := by ring
    rw [e] at h
    exact h

theorem pb_frameMoveN (o x : Fin k) : ∀ n, PB (frameMoveN o x n) (3 * n + 1)
  | 0 => pb_nop o
  | n + 1 => by
    have h := (pb_prim (.snoc o true)).seq ((pb_prim (.snocHead o x)).seq
      ((pb_prim (.tail x)).seq (pb_frameMoveN o x n)))
    have e : 1 + (1 + (1 + (3 * n + 1))) = 3 * (n + 1) + 1 := by ring
    rw [e] at h
    exact h

/-! ### The machine of a straight-line program -/

/-- The clock of a program costing at most `N` primitives, on inputs at most `n` long. -/
def progClock (n N : ℕ) : ℕ := (2 * n + 2) + primTime N n + (2 * (n + N) + 2)

/-- The machine of the program `p` over `k` tapes, input on tape `0` and output on tape `1`, with
the clock `progClock n N`. -/
noncomputable def progMachine {k : ℕ} (p : Prog (k + 2)) (n N : ℕ) : Machine :=
  Kit.machineC (.prog p) 0 1 (progClock n N)

/-- **The output of `progMachine`**: on an input at most `n` long, the point mass at the word that
the run of `p` leaves on tape `1`. -/
theorem run_progMachine {k : ℕ} (p : Prog (k + 2)) (hwf : p.WF) (hcf : p.CoinFree) {n N : ℕ}
    (hpb : PB p N) (x : List Bool) (hx : x.length ≤ n) :
    (progMachine p n N).run x = PMF.pure (Prog.run p (inputStore 0 x) 1) := by
  have hT : XProg.totalTimeT (.prog p) 0 1 n ≤ progClock n N :=
    Kit.totalTimeT_le (Kit.xubp_prog (hpb n)) 0 1
  rw [progMachine, Kit.run_machineC (.prog p) hwf 0 1 hT x hx,
    Kit.law_eq_run_flat_of_coinFree (.prog p) (XProg.coinFree_prog hcf), PMF.pure_map]
  rfl

theorem deterministic_progMachine {k : ℕ} (p : Prog (k + 2)) (hcf : p.CoinFree) (n N : ℕ) :
    (progMachine p n N).Deterministic :=
  Kit.deterministic_machineC (.prog p) (XProg.coinFree_prog hcf) 0 1 _

theorem cost_progMachine {k : ℕ} (p : Prog (k + 2)) (n N : ℕ) :
    (progMachine p n N).cost =
      progClock n N + 6 * (p.size + 4) * 3 ^ (k + 2) * 3 ^ 0 *
        Machine.entryBits (k + 2) (p.size + 4) 0 := by
  rw [progMachine, Kit.cost_machineC]
  rfl

theorem states_progMachine {k : ℕ} (p : Prog (k + 2)) (n N : ℕ) :
    (progMachine p n N).states = p.size + 4 := by
  have h : (progMachine p n N).states = ((XProg.prog p).toMachineT 0 1 0).states := rfl
  rw [h, XProg.states_toMachineT, XProg.card_state]
  rfl

theorem tapes_progMachine {k : ℕ} (p : Prog (k + 2)) (n N : ℕ) :
    (progMachine p n N).tapes = k + 2 := rfl

theorem time_progMachine {k : ℕ} (p : Prog (k + 2)) (n N : ℕ) :
    (progMachine p n N).time = progClock n N := rfl

/-- **The composition factor of `progMachine`** (`Machine.andThenFactor`, the factor by which
putting it in front of a machine multiplies that machine's cost), in closed form. -/
theorem andThenFactor_progMachine {k : ℕ} (p : Prog (k + 2)) (n N : ℕ) :
    (progMachine p n N).andThenFactor =
      27 * (progClock n N + 2 * (p.size + 4) + 11) * 3 ^ (k + 2) *
        (16 + 4 * (k + 2) + Nat.size (progClock n N + 2 * (p.size + 4) + 11)) +
        4 * progClock n N + 10 := by
  simp only [Machine.andThenFactor, states_progMachine, tapes_progMachine, time_progMachine]

/-! ### Program sizes (the compiled machine has `size + 4` states) -/

theorem size_nop (i : Fin k) : (Prog.nop i).size = 36 := rfl

theorem size_emitW (o : Fin k) : ∀ C : List Bool, (emitW o C).size = 60 * C.length + 36
  | [] => rfl
  | _ :: bs => by
    simp only [emitW, Prog.size, size_emitW o bs, List.length_cons, Prim.pad]
    ring

theorem size_dropN (x : Fin k) : ∀ n, (dropN x n).size = 36 * n + 36
  | 0 => rfl
  | n + 1 => by
    simp only [dropN, Prog.size, size_dropN x n, Prim.pad]
    ring

theorem size_moveN (o x : Fin k) : ∀ n, (moveN o x n).size = 96 * n + 36
  | 0 => rfl
  | n + 1 => by
    simp only [moveN, Prog.size, size_moveN o x n, Prim.pad]
    ring

theorem size_frameMoveN (o x : Fin k) : ∀ n, (frameMoveN o x n).size = 156 * n + 36
  | 0 => rfl
  | n + 1 => by
    simp only [frameMoveN, Prog.size, size_frameMoveN o x n, Prim.pad]
    ring

/-! ### Reductions between search games -/

/-- **The arithmetic of a reduction.** An adversary of cost `c_A ≥ 1` winning with probability
`adv ≤ c · gain + δ`, where `gain` is the success probability of an attacker of cost at most
`F · c_A` against a problem with `k` bits, meets `λ` bits whenever `2^λ (c F + 2^k δ) ≤ 2^k`. -/
theorem winBits_of_reduction {secBits k F cA cB : ℕ} {c δ adv gain : ℝ} (hc : 0 ≤ c) (hδ : 0 ≤ δ)
    (hcA : 1 ≤ cA) (hadv : adv ≤ c * gain + δ) (hcost : cB ≤ F * cA)
    (hhard : (2 : ℝ) ^ k * gain ≤ cB)
    (hpar : (2 : ℝ) ^ secBits * (c * F + 2 ^ k * δ) ≤ 2 ^ k) : WinBits secBits cA adv := by
  unfold WinBits
  have hk : (0 : ℝ) < 2 ^ k := by positivity
  have hl : (0 : ℝ) < 2 ^ secBits := by positivity
  have hcA' : (1 : ℝ) ≤ cA := by exact_mod_cast hcA
  have hcost' : (cB : ℝ) ≤ F * cA := by exact_mod_cast hcost
  -- `2^k · c · gain ≤ c · F · c_A`
  have h1 : (2 : ℝ) ^ k * (c * gain) ≤ c * F * cA := by
    have := mul_le_mul_of_nonneg_left (hhard.trans hcost') hc
    nlinarith
  have h2 : (2 : ℝ) ^ k * δ ≤ 2 ^ k * δ * cA := by
    have : 0 ≤ (2 : ℝ) ^ k * δ := by positivity
    nlinarith
  have h3 : (2 : ℝ) ^ k * ((2 : ℝ) ^ secBits * adv) ≤ 2 ^ secBits * (c * F + 2 ^ k * δ) * cA := by
    have := mul_le_mul_of_nonneg_left hadv (le_of_lt (mul_pos hk hl))
    nlinarith
  have h4 : (2 : ℝ) ^ secBits * (c * F + 2 ^ k * δ) * cA ≤ 2 ^ k * cA :=
    mul_le_mul_of_nonneg_right hpar (by positivity)
  exact le_of_mul_le_mul_left (h3.trans h4) hk

/-- `μ` is at most `c · ν` pointwise, up to a defect of total mass at most `δ`. -/
def Dominated {α : Type} (μ ν : PMF α) (c δ : ℝ) : Prop :=
  ∃ e : α → ℝ≥0∞, (∀ a, μ a ≤ ENNReal.ofReal c * ν a + e a) ∧ ∑' a, e a ≤ ENNReal.ofReal δ

/-- **Domination transfers expectations** of functions with values in `[0, 1]`. -/
theorem tsum_mul_le_of_dominated {α : Type} {μ ν : PMF α} {c δ : ℝ} (h : Dominated μ ν c δ)
    (f : α → ℝ≥0∞) (hf : ∀ a, f a ≤ 1) :
    ∑' a, μ a * f a ≤ ENNReal.ofReal c * ∑' a, ν a * f a + ENNReal.ofReal δ := by
  obtain ⟨e, he, hδ⟩ := h
  calc ∑' a, μ a * f a ≤ ∑' a, (ENNReal.ofReal c * (ν a * f a) + e a) := by
        refine ENNReal.tsum_le_tsum fun a => ?_
        calc μ a * f a ≤ (ENNReal.ofReal c * ν a + e a) * f a := by gcongr; exact he a
          _ = ENNReal.ofReal c * (ν a * f a) + e a * f a := by ring
          _ ≤ ENNReal.ofReal c * (ν a * f a) + e a := by
            gcongr; exact mul_le_of_le_one_right' (hf a)
    _ = ENNReal.ofReal c * ∑' a, ν a * f a + ∑' a, e a := by
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_left]
    _ ≤ _ := by gcongr

/-- Pointwise domination without defect is domination. -/
theorem dominated_of_le {α : Type} {μ ν : PMF α} {c : ℝ}
    (h : ∀ a, μ a ≤ ENNReal.ofReal c * ν a) : Dominated μ ν c 0 :=
  ⟨fun _ => 0, fun a => by simpa using h a, by simp⟩

/-- Expectation over a `bind`. -/
theorem tsum_bind_mul {α β : Type} (μ : PMF α) (g : α → PMF β) (h : β → ℝ≥0∞) :
    ∑' z, (μ.bind g) z * h z = ∑' a, μ a * ∑' z, g a z * h z := by
  simp only [PMF.bind_apply]
  calc ∑' z, (∑' a, μ a * g a z) * h z = ∑' z, ∑' a, μ a * g a z * h z :=
        tsum_congr fun z => by rw [ENNReal.tsum_mul_right]
    _ = ∑' a, ∑' z, μ a * g a z * h z := ENNReal.tsum_comm
    _ = _ := tsum_congr fun a => by
        rw [← ENNReal.tsum_mul_left]
        exact tsum_congr fun z => by ring

/-- Expectation over a `map`. -/
theorem tsum_map_mul {α β : Type} (μ : PMF α) (g : α → β) (h : β → ℝ≥0∞) :
    ∑' z, (μ.map g) z * h z = ∑' a, μ a * h (g a) := by
  rw [← PMF.bind_pure_comp, tsum_bind_mul]
  refine tsum_congr fun a => ?_
  congr 1
  simp only [Function.comp_apply, PMF.pure_apply]
  rw [tsum_eq_single (g a) (fun z hz => by simp [hz])]
  simp

/-- The success probability of a search attacker, as an expectation. -/
theorem solveProb_eq (B : Machine) (D : PMF (List Bool × Set (List Bool))) :
    B.solveProb D = (∑' z, D z * (B.run z.1).toOuterMeasure z.2).toReal := rfl

/-- The probability of an event, as an expectation of its outer measure. -/
theorem prob_bind_eq {α β : Type} (μ : PMF α) (g : α → PMF β) (E : β → Prop) :
    prob (μ.bind g) E = (∑' a, μ a * (g a).toOuterMeasure {b | E b}).toReal := by
  rw [prob, PMF.toOuterMeasure_bind_apply]

/-- The probability that a guess drawn from `ρ` equals a fixed `x`. -/
theorem toOuterMeasure_map_guess (ρ : PMF (List Bool)) (x : List Bool) :
    (ρ.map fun g => (g, x)).toOuterMeasure {r | r.1 = r.2} = ρ x := by
  rw [PMF.toOuterMeasure_map_apply]
  have : (fun g : List Bool => (g, x)) ⁻¹' {r | r.1 = r.2} = {x} := by
    ext g; simp
  rw [this, PMF.toOuterMeasure_apply_singleton]

/-! ### Sampling `Z_q` with fair coins -/

/-- `r ←R {0, …, 2^t − 1}` (`t` fair coins), then `r mod q`. -/
noncomputable def expSampler (q t : ℕ) : PMF ℕ :=
  (Cslib.Probability.PMF.uniformOfFintype (Fin (2 ^ t))).map fun r => r.val % q

/-- The uniform law on `{0, …, q − 1}` (on `{0}` if `q = 0`), as the discrete-log problems sample
exponents (`DLog.GroupDesc.expLaw`). -/
noncomputable def uniformZ (q : ℕ) : PMF ℕ :=
  (Cslib.Probability.PMF.uniformOfFintype (Fin (q - 1 + 1))).map fun i => i.val

theorem uniformZ_apply {q : ℕ} (hq : 1 ≤ q) (a : ℕ) :
    uniformZ q a = if a < q then (q : ℝ≥0∞)⁻¹ else 0 := by
  rw [uniformZ, PMF.map_apply]
  have hc : (q - 1 + 1 : ℕ) = q := by omega
  split_ifs with ha
  · rw [tsum_eq_single (⟨a, by omega⟩ : Fin (q - 1 + 1))]
    · simp [hc]
    · intro b hb
      have : a ≠ b.val := fun h => hb (Fin.ext h.symm)
      simp [this]
  · refine ENNReal.tsum_eq_zero.mpr fun b => ?_
    have : a ≠ b.val := by have := b.isLt; omega
    simp [this]

/-- At most `N / q + 1` numbers below `N` have a given residue mod `q`. -/
theorem card_residue_le (N q a : ℕ) (hq : 1 ≤ q) :
    ((Finset.range N).filter fun r => r % q = a).card ≤ N / q + 1 := by
  have h : ((Finset.range N).filter fun r => r % q = a).card ≤ (Finset.range (N / q + 1)).card := by
    refine Finset.card_le_card_of_injOn (fun r => r / q) ?_ ?_
    · intro r hr
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hr
      simp only [Finset.coe_range, Set.mem_Iio]
      exact Nat.lt_succ_of_le (Nat.div_le_div_right hr.1.le)
    · intro r hr r' hr' he
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hr hr'
      have e1 := Nat.div_add_mod r q
      have e2 := Nat.div_add_mod r' q
      simp only at he
      rw [hr.2] at e1
      rw [hr'.2] at e2
      rw [← e1, ← e2, he]
  simpa using h

/-- **The fair-coin sampler of `Z_q` is close to uniform**: pointwise, its law is at most
`1 + q / 2^t` times the uniform law on `Z_q`. -/
theorem expSampler_le {q : ℕ} (hq : 1 ≤ q) (t a : ℕ) :
    expSampler q t a ≤ ENNReal.ofReal (1 + q / 2 ^ t) * uniformZ q a := by
  classical
  have hcount : expSampler q t a =
      (((Finset.range (2 ^ t)).filter fun r => r % q = a).card : ℝ≥0∞) * ((2 ^ t : ℕ) : ℝ≥0∞)⁻¹ := by
    rw [expSampler, PMF.map_apply, tsum_fintype]
    simp only [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fin]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    congr 2
    refine Finset.card_bij (fun r _ => r.val) ?_ ?_ ?_
    · intro r hr; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      simp [hr.symm]
    · intro r _ r' _ h; exact Fin.ext h
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_range] at hr
      exact ⟨⟨r, hr.1⟩, by simp [hr.2], rfl⟩
  rw [uniformZ_apply hq]
  split_ifs with ha
  · rw [hcount]
    have hc := card_residue_le (2 ^ t) q a hq
    have h2 : (0 : ℝ) < 2 ^ t := by positivity
    have hqr : (0 : ℝ) < q := by exact_mod_cast hq
    -- both sides are finite reals
    have lhs : (((Finset.range (2 ^ t)).filter fun r => r % q = a).card : ℝ≥0∞) *
        ((2 ^ t : ℕ) : ℝ≥0∞)⁻¹ =
        ENNReal.ofReal ((((Finset.range (2 ^ t)).filter fun r => r % q = a).card : ℝ) / 2 ^ t) := by
      rw [ENNReal.ofReal_div_of_pos h2, ENNReal.ofReal_natCast, div_eq_mul_inv]
      congr
      rw [show ((2 : ℝ) ^ t) = ((2 ^ t : ℕ) : ℝ) by push_cast; rfl, ENNReal.ofReal_natCast]
    have rhs : ENNReal.ofReal (1 + q / 2 ^ t) * (q : ℝ≥0∞)⁻¹ =
        ENNReal.ofReal ((1 + q / 2 ^ t) / q) := by
      rw [ENNReal.ofReal_div_of_pos hqr, ENNReal.ofReal_natCast]
      exact (div_eq_mul_inv _ _).symm
    rw [lhs, rhs]
    apply ENNReal.ofReal_le_ofReal
    rw [div_le_div_iff₀ h2 hqr]
    have hc' : ((((Finset.range (2 ^ t)).filter fun r => r % q = a).card : ℕ) : ℝ) ≤
        ((2 ^ t / q : ℕ) : ℝ) + 1 := by exact_mod_cast hc
    have hdiv : ((2 ^ t / q : ℕ) : ℝ) * q ≤ 2 ^ t := by
      have := Nat.div_mul_le_self (2 ^ t) q
      exact_mod_cast this
    have e : (1 + q / 2 ^ t) * (2 : ℝ) ^ t = 2 ^ t + q := by field_simp
    rw [e]
    nlinarith
  · rw [mul_zero]
    rw [expSampler, PMF.map_apply]
    refine le_of_eq (ENNReal.tsum_eq_zero.mpr fun r => ?_)
    have : a ≠ r.val % q := by have := Nat.mod_lt r.val (by omega : 0 < q); omega
    simp [this]

theorem expSampler_dominated {q : ℕ} (hq : 1 ≤ q) (t : ℕ) :
    Dominated (expSampler q t) (uniformZ q) (1 + q / 2 ^ t) 0 :=
  dominated_of_le (expSampler_le hq t)

end Foundations.NumberKit
