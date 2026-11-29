import Definitions.Def_Foundations_ModArith
import Definitions.Def_Foundations_RSATDF_MRBasesNZ

/-!
# Miller–Rabin with hard-wired bases as a tape program (WIP part 1: register framework)
-/

namespace Foundations.RSATDF.MRProg

open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo SigabaNeo.Tape.Prog Foundations.ModArith

/-! ### Registers -/

/-- The number of registers. -/
abbrev NR : ℕ := 24
/-- The number of tapes: the registers, then `23` scratch tapes. -/
abbrev NT : ℕ := 47

/-- A register file. -/
abbrev Regs := Fin NR → List Bool

/-- The tape of a register. -/
def reg (j : Fin NR) : Fin NT := ⟨j.val, Nat.lt_of_lt_of_le j.isLt (by decide)⟩

/-- The store of a register file: the registers on tapes `0 … 23`, blank scratch. -/
def G (r : Regs) : Store NT := fun i => if h : i.val < NR then r ⟨i.val, h⟩ else []

@[simp] theorem G_reg (r : Regs) (j : Fin NR) : G r (reg j) = r j := by
  simp [G, reg]

theorem G_hi (r : Regs) (i : Fin NT) (h : NR ≤ i.val) : G r i = [] := by
  simp only [G]; rw [dif_neg (by omega)]

theorem reg_inj : Function.Injective reg := fun a b h => by
  simp only [reg, Fin.mk.injEq] at h; exact Fin.ext h

theorem update_G (r : Regs) (j : Fin NR) (v : List Bool) :
    Function.update (G r) (reg j) v = G (Function.update r j v) := by
  funext i
  by_cases hi : i.val < NR
  · have hi' : i = reg ⟨i.val, hi⟩ := Fin.ext rfl
    rw [hi', G_reg]
    by_cases hij : (⟨i.val, hi⟩ : Fin NR) = j
    · rw [hij, Function.update_self, Function.update_self]
    · rw [Function.update_of_ne (fun h => hij (reg_inj h)), Function.update_of_ne hij, G_reg]
  · have hne : i ≠ reg j := fun h => hi (h ▸ j.isLt)
    rw [Function.update_of_ne hne, G_hi _ _ (by omega), G_hi _ _ (by omega)]

/-! ### Primitives on registers -/

theorem run_cpR (a b : Fin NR) (r : Regs) :
    run (cp (reg a) (reg b)) (G r) = G (Function.update r a (r b)) := by
  rw [run_copy, G_reg, update_G]

theorem run_clrR (a : Fin NR) (r : Regs) :
    run (clr (reg a)) (G r) = G (Function.update r a []) := by
  rw [run_clear, update_G]

theorem run_tailR (a : Fin NR) (r : Regs) :
    run (prim (.tail (reg a))) (G r) = G (Function.update r a (r a).tail) := by
  rw [run_tail, G_reg, update_G]

theorem run_ppR (a b : Fin NR) (r : Regs) :
    run (pp (reg a) (reg b)) (G r) =
      G (Function.update (Function.update r a (r a).tail) b ((r a).take 1)) := by
  rw [run_pop, G_reg, update_G, update_G]

theorem run_pushR (a f : Fin NR) (r : Regs) :
    run (push (reg a) (reg f)) (G r) = G (Function.update r a ((r a ++ [hd (r f)]).tail)) := by
  rw [run_push, G_reg, G_reg, update_G]

theorem run_nopR (a : Fin NR) (r : Regs) : run (nop (reg a)) (G r) = G r := run_nop _ _

theorem run_ifBitR (c : Fin NR) (p q : Prog NT) (r : Regs) :
    run (ifBit (reg c) p q) (G r) = if hd (r c) = true then run p (G r) else run q (G r) := by
  rw [run_ifBit, G_reg]

/-- **Loops on registers.** If the body maps `G r` to `G (step r)` whenever `I r`, never touches
the counter `c` (`step` commutes with writing `c`), and `I` does not read `c`, then the loop runs
`step` once per bit of the counter and leaves it blank. -/
theorem run_loopR (c : Fin NR) (body : Prog NT) (step : Regs → Regs) (I : Regs → Prop)
    (hstep : ∀ r, I r → run body (G r) = G (step r))
    (hc : ∀ r w, step (Function.update r c w) = Function.update (step r) c w)
    (hIc : ∀ r w, I r → I (Function.update r c w))
    (hI : ∀ r, I r → I (step r)) :
    ∀ (w : List Bool) (r : Regs), I r →
      run (loop (reg c) body) (G (Function.update r c w)) =
        G (Function.update (step^[w.length] r) c []) := by
  intro w
  induction w with
  | nil => intro r _; rw [run_loop, G_reg, Function.update_self]; rfl
  | cons x w ih =>
    intro r hr
    rw [run_loop, G_reg, Function.update_self, List.length_cons, Function.iterate_succ_apply]
    have h1 : run body (tailAt (reg c) (G (Function.update r c (x :: w)))) =
        G (Function.update (step r) c w) := by
      rw [tailAt, G_reg, Function.update_self, update_G, Function.update_idem, List.tail_cons,
        hstep _ (hIc r w hr), hc]
    have h2 := ih (step r) (hI r hr)
    rw [run_loop, G_reg, Function.update_self] at h2
    rw [h1, h2, Function.iterate_succ_apply]

/-! ### Placed arithmetic -/

theorem run_powR (u : Fin 28 → Fin NT) (hu : Function.Injective u) {o b e m c : Fin NR}
    (h0 : u 0 = reg o) (h1 : u 1 = reg b) (h2 : u 2 = reg e) (h3 : u 3 = reg m) (h4 : u 4 = reg c)
    (hs : ∀ i : Fin 28, 5 ≤ i.val → NR ≤ (u i).val) (r : Regs)
    (hb : (r b).length = (r m).length) (hcl : (r c).length = (r m).length) (hm0 : r m ≠ [])
    (hbv : val (r b) < val (r m)) (hcv : val (r c) < val (r m))
    (hmv : 2 * val (r m) ≤ 2 ^ (r m).length) :
    run (map u powModP) (G r) = G (Function.update r o (powModW (r m) (r c) (r b) (r e))) := by
  rw [run_map_powModP hu (G r) (fun i hi => G_hi _ _ (hs i hi))
    (by rw [h1, h3, G_reg, G_reg]; exact hb) (by rw [h4, h3, G_reg, G_reg]; exact hcl)
    (by rw [h3, G_reg]; exact hm0) (by rw [h1, h3, G_reg, G_reg]; exact hbv)
    (by rw [h4, h3, G_reg, G_reg]; exact hcv) (by rw [h3, G_reg]; exact hmv)]
  rw [h0, h1, h2, h3, h4, G_reg, G_reg, G_reg, G_reg, update_G]

theorem run_mulR (u : Fin 20 → Fin NT) (hu : Function.Injective u) {o x y m : Fin NR}
    (h0 : u 0 = reg o) (h1 : u 1 = reg x) (h2 : u 2 = reg y) (h3 : u 3 = reg m)
    (hs : ∀ i : Fin 20, 4 ≤ i.val → NR ≤ (u i).val) (r : Regs)
    (hx : (r x).length = (r m).length) (hm0 : r m ≠ []) (hxv : val (r x) < val (r m))
    (hmv : 2 * val (r m) ≤ 2 ^ (r m).length) :
    run (map u mulModP) (G r) = G (Function.update r o (mulModW (r m) (r x) (r y))) := by
  rw [run_map_mulModP hu (G r) (fun i hi => G_hi _ _ (hs i hi))
    (by rw [h1, h3, G_reg, G_reg]; exact hx) (by rw [h3, G_reg]; exact hm0)
    (by rw [h1, h3, G_reg, G_reg]; exact hxv) (by rw [h3, G_reg]; exact hmv)]
  rw [h0, h1, h2, h3, G_reg, G_reg, G_reg, update_G]

theorem run_ltR (u : Fin 11 → Fin NT) (hu : Function.Injective u) {o x y : Fin NR}
    (h0 : u 0 = reg o) (h2 : u 2 = reg x) (h3 : u 3 = reg y)
    (hs : ∀ i : Fin 11, (i = 1 ∨ 4 ≤ i.val) → NR ≤ (u i).val) (r : Regs)
    (hl : (r x).length = (r y).length) (hx0 : r x ≠ []) :
    run (map u ltP) (G r) = G (Function.update r o [decide (val (r x) < val (r y))]) := by
  have hc : Clean11 (G r ∘ u) :=
    ⟨G_hi _ _ (hs 1 (Or.inl rfl)), fun i hi => G_hi _ _ (hs i (Or.inr hi))⟩
  rw [run_map_eq_update hu _ (G r) 0 _ (run_ltP _ hc (by simp [h2, h3, hl]) (by simp [h2, hx0]))]
  simp only [Function.comp_apply, h0, h2, h3, G_reg, update_G]

theorem run_subR (u : Fin 11 → Fin NT) (hu : Function.Injective u) {o x y : Fin NR}
    (h0 : u 0 = reg o) (h2 : u 2 = reg x) (h3 : u 3 = reg y)
    (hs : ∀ i : Fin 11, (i = 1 ∨ 4 ≤ i.val) → NR ≤ (u i).val) (r : Regs)
    (hl : (r x).length = (r y).length) :
    run (map u subP) (G r) = G (Function.update r o (subW (r x) (r y))) := by
  have hc : Clean11 (G r ∘ u) :=
    ⟨G_hi _ _ (hs 1 (Or.inl rfl)), fun i hi => G_hi _ _ (hs i (Or.inr hi))⟩
  rw [run_map_eq_update hu _ (G r) 0 _ (run_subP _ hc (by simp [h2, h3, hl]))]
  simp only [Function.comp_apply, h0, h2, h3, G_reg, update_G]

end Foundations.RSATDF.MRProg
