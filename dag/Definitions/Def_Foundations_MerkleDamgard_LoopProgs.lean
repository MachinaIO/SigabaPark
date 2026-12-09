import Definitions.Def_Foundations_MachineLoop
import Definitions.Def_Foundations_MerkleDamgard_Wrapper
import SigabaNeoStd.Machines.Prog.Lookup

/-!
# Tape programs for the Merkle–Damgård loop: quadratic clocks and atomic operations

Building blocks for the glue of the Merkle–Damgård loop machine
(`Def_Foundations_MerkleDamgard_LoopMachines`): framed tape programs (`XProg`) on `17` tapes whose
clocks are **quadratic** in a bound on the input, with explicit constants.

* `P2 p a b`: from tapes at most `M` long, `p` takes at most `a (M+1)²` steps and leaves every
  tape at most `b (M+1)` long (`Kit.XUBP`). It composes: `P2.seq`, `P2.frame`, `P2.ifBlank`,
  `P2.ifBit`; atomic cases `p2_unfrP`, `p2_frP`, `p2_appP`, `p2_loopFree`.
* Atomic operations with their pure semantics (`Prog.run` of the flattening):
  `unfrX a b` (consume the first frame of tape `a`, append its word to tape `b`),
  `appFr r a` (append `frame (s a)` to tape `r`), `apW o w` (append the constant word `w`),
  `moveB` (move the first `ℓ` bits of tape `4` to tape `16`), `padP` (append the padding block
  of the Merkle–Damgård construction to tape `4`, for words of at most `L` bits).

Tapes `7, 8` (frame counter and flag) and `12, 13, 14` (scratch) are blank between operations.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Foundations.MerkleDamgard.MDL

open SigabaNeo SigabaNeo.Tape Cslib Turing

/-! ### Quadratic clocks -/

section P2

variable {k : ℕ}

/-- From tapes at most `M` long: at most `a (M+1)²` steps, tapes at most `b (M+1)` long. -/
def P2 (p : XProg k) (a b : ℕ) : Prop := ∀ M, Kit.XUBP p M (a * (M + 1) ^ 2) (b * (M + 1))

theorem P2.mono {p : XProg k} {a b a' b' : ℕ} (h : P2 p a b) (ha : a ≤ a') (hb : b ≤ b') :
    P2 p a' b' := fun M =>
  (h M).mono (Nat.mul_le_mul_right _ ha) (Nat.mul_le_mul_right _ hb)

theorem P2.seq {p q : XProg k} {a b a' b' : ℕ} (hp : P2 p a b) (hq : P2 q a' b') :
    P2 (.seq p q) (a + a' * (b + 1) ^ 2) (b' * (b + 1)) := by
  intro M
  have h := (hp M).seq (hq (b * (M + 1)))
  have e : b * (M + 1) + 1 ≤ (b + 1) * (M + 1) := by nlinarith
  refine h.mono ?_ ?_
  · have : (b * (M + 1) + 1) ^ 2 ≤ ((b + 1) * (M + 1)) ^ 2 := Nat.pow_le_pow_left e 2
    have : a' * (b * (M + 1) + 1) ^ 2 ≤ a' * ((b + 1) * (M + 1)) ^ 2 := Nat.mul_le_mul_left _ this
    nlinarith
  · have := Nat.mul_le_mul_left b' e
    nlinarith

theorem P2.frame {m : ℕ} (e : Fin m ↪ Fin k) {p : XProg m} {a b : ℕ} (h : P2 p a b)
    (hb : 1 ≤ b) : P2 (.frame e p) a b := fun M =>
  Kit.xubp_frame e (h M) (by nlinarith)

theorem xubp_ifBlank {i : Fin k} {p q : XProg k} {M T M' U M'' : ℕ} (hp : Kit.XUBP p M T M')
    (hq : Kit.XUBP q M U M'') : Kit.XUBP (.ifBlank i p q) M (T + U + 1) (M' + M'') := by
  intro ℓ hℓ
  refine ⟨?_, fun t => ?_⟩
  · show max _ _ + 1 ≤ _
    have := (hp ℓ hℓ).1; have := (hq ℓ hℓ).1; omega
  · show max _ _ ≤ _
    have := (hp ℓ hℓ).2 t; have := (hq ℓ hℓ).2 t; omega

theorem xubp_ifBit {i : Fin k} {p q : XProg k} {M T M' U M'' : ℕ} (hp : Kit.XUBP p M T M')
    (hq : Kit.XUBP q M U M'') : Kit.XUBP (.ifBit i p q) M (T + U + 1) (M' + M'') := by
  intro ℓ hℓ
  refine ⟨?_, fun t => ?_⟩
  · show max _ _ + 1 ≤ _
    have := (hp ℓ hℓ).1; have := (hq ℓ hℓ).1; omega
  · show max _ _ ≤ _
    have := (hp ℓ hℓ).2 t; have := (hq ℓ hℓ).2 t; omega

theorem P2.ifBlank {i : Fin k} {p q : XProg k} {a b a' b' : ℕ} (hp : P2 p a b) (hq : P2 q a' b') :
    P2 (.ifBlank i p q) (a + a' + 1) (b + b') := by
  intro M
  have h1 : 1 ≤ (M + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  refine (xubp_ifBlank (hp M) (hq M)).mono ?_ ?_
  · nlinarith
  · nlinarith

theorem P2.ifBit {i : Fin k} {p q : XProg k} {a b a' b' : ℕ} (hp : P2 p a b) (hq : P2 q a' b') :
    P2 (.ifBit i p q) (a + a' + 1) (b + b') := by
  intro M
  have h1 : 1 ≤ (M + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  refine (xubp_ifBit (hp M) (hq M)).mono ?_ ?_
  · nlinarith
  · nlinarith

theorem p2_unfrP : P2 (.prog Prog.unfrP : XProg 4) 20 2 := fun M =>
  (Kit.xubp_prog (Prog.ubp_unfrP M)).mono (by rw [MLoop.unfrT_eq]; nlinarith) (by omega)

theorem p2_frP : P2 (.prog Prog.frP : XProg 3) 45 3 := fun M =>
  (Kit.xubp_prog (Prog.ubp_frP M)).mono (by simp only [Prog.frT]; nlinarith) (by omega)

theorem p2_appP : P2 (.prog MLoop.appP : XProg 4) 44 2 := fun M =>
  (Kit.xubp_prog (MLoop.ubp_appP M)).mono (by simp only [MLoop.appTime]; nlinarith) (by omega)

theorem p2_loopFree (p : Prog k) (hp : p.LoopFree) :
    P2 (.prog p) (Prog.pcount p * (2 * Prog.pcount p + 5)) (Prog.pcount p + 1) := by
  intro M ℓ hℓ
  refine ⟨(Prog.timeBoundT_le_pcount p hp ℓ hℓ).trans ?_,
    fun t => (Prog.lenBoundT_le_pcount p hp ℓ hℓ t).trans (by nlinarith)⟩
  set P := Prog.pcount p
  have h1 : M + 1 ≤ (M + 1) ^ 2 := by nlinarith
  have : 2 * (M + P) + 5 ≤ (2 * P + 5) * (M + 1) ^ 2 := by nlinarith
  calc P * (2 * (M + P) + 5) ≤ P * ((2 * P + 5) * (M + 1) ^ 2) := Nat.mul_le_mul_left _ this
    _ = _ := by ring

end P2

/-! ### Atomic operations on 17 tapes -/

/-- A store on the tapes of the glue. -/
abbrev St := Store 17

/-- The relabelling of `unfrP` from tape `a` to tape `b` (counter `7`, flag `8`). -/
def eU (a b : Fin 17) : Fin 4 → Fin 17 := ![a, b, 7, 8]

/-- **Unframe**: consume the first frame of tape `a`, append its word to tape `b`. -/
def unfrX (a b : Fin 17) (h : Function.Injective (eU a b)) : XProg 17 :=
  .frame ⟨eU a b, h⟩ (.prog Prog.unfrP)

theorem run_unfrX (a b : Fin 17) (h : Function.Injective (eU a b)) (s : St) (w r : List Bool)
    (ha : s a = MultiTapeTM.frame w ++ r) (h8 : s 8 = []) :
    Prog.run (XProg.flat (unfrX a b h)) s =
      Function.update (Function.update (Function.update s a r) b (s b ++ w)) 7 [] :=
  Kit.run_map_unfrP h s w r ha h8

theorem p2_unfrX (a b : Fin 17) (h : Function.Injective (eU a b)) : P2 (unfrX a b h) 20 2 :=
  P2.frame _ p2_unfrP (by norm_num)

theorem wf_unfrX (a b : Fin 17) (h : Function.Injective (eU a b)) : (unfrX a b h).WF :=
  Prog.wf_unfrP

theorem coinFree_unfrX (a b : Fin 17) (h : Function.Injective (eU a b)) :
    (unfrX a b h).CoinFree := Prog.coinFree_unfrP

/-- The relabelling of `frP` on tape `12` (counter `7`, scratch `8`). -/
def eF : Fin 3 ↪ Fin 17 := ⟨![12, 7, 8], by decide⟩

/-- The relabelling of `appP` appending tape `12` to tape `r` (scratch `13`, `14`). -/
def eA (r a : Fin 17) : Fin 4 → Fin 17 := ![r, a, 13, 14]

/-- **Append a frame**: `r := r ++ frame (s a)` (through tape `12`). -/
def appFr (r a : Fin 17) (h : Function.Injective (eA r 12)) : XProg 17 :=
  .seq (.prog (.prim (.copy 12 a))) <|
  .seq (.frame eF (.prog Prog.frP)) <|
  .seq (.frame ⟨eA r 12, h⟩ (.prog MLoop.appP)) (.prog (.prim (.clear 12)))

/-- The scratch tapes are blank. -/
def Clean (s : St) : Prop := s 7 = [] ∧ s 8 = [] ∧ s 12 = [] ∧ s 13 = [] ∧ s 14 = []

theorem run_appFr (r a : Fin 17) (h : Function.Injective (eA r 12)) (hr7 : r ≠ 7) (hr8 : r ≠ 8)
    (s : St) (hs : Clean s) :
    Prog.run (XProg.flat (appFr r a h)) s =
      Function.update s r (s r ++ MultiTapeTM.frame (s a)) := by
  obtain ⟨h7, h8, h12, h13, h14⟩ := hs
  have hr12 : r ≠ 12 := fun e => absurd (h (show eA r 12 0 = eA r 12 1 by simp [eA, e])) (by decide)
  have hr13 : r ≠ 13 := fun e => absurd (h (show eA r 12 0 = eA r 12 2 by simp [eA, e])) (by decide)
  have hr14 : r ≠ 14 := fun e => absurd (h (show eA r 12 0 = eA r 12 3 by simp [eA, e])) (by decide)
  simp only [appFr, XProg.flat, Prog.run_seq, Prog.run_prim, Prim.apply]
  rw [Kit.run_map_frP eF.injective _ (by simp [eF, h8])]
  simp only [Function.Embedding.coeFn_mk]
  rw [MLoop.run_map_appP h]
  funext t
  simp only [eF, eA, Function.Embedding.coeFn_mk, Function.update_apply]
  by_cases t12 : t = 12
  · subst t12; simp [h12, Ne.symm hr12]
  by_cases t13 : t = 13
  · subst t13; simp [h13, Ne.symm hr13]
  by_cases t14 : t = 14
  · subst t14; simp [h14, Ne.symm hr14]
  by_cases t7 : t = 7
  · subst t7; simp [h7, Ne.symm hr7]
  by_cases tr : t = r
  · subst tr; simp [hr12, hr13, hr14, hr7]
  simp [t12, t13, t14, t7, tr]


theorem p2_prim {k : ℕ} (p : Prim k) : P2 (.prog (.prim p)) 7 2 :=
  (p2_loopFree (.prim p) trivial).mono (by simp [Prog.pcount]) (by simp [Prog.pcount])

theorem p2_appFr : ∃ A B, ∀ (r a : Fin 17) (h : Function.Injective (eA r 12)),
    P2 (appFr r a h) A B :=
  ⟨_, _, fun r a h => (p2_prim (.copy 12 a)).seq
    ((P2.frame eF p2_frP (by norm_num)).seq
    ((P2.frame _ p2_appP (by norm_num)).seq (p2_prim (.clear 12))))⟩

theorem wf_appFr (r a : Fin 17) (h : Function.Injective (eA r 12)) : (appFr r a h).WF :=
  ⟨trivial, Prog.wf_frP, MLoop.wf_appP, trivial⟩

theorem coinFree_appFr (r a : Fin 17) (h : Function.Injective (eA r 12)) :
    (appFr r a h).CoinFree := rfl

/-- **Append a constant word** to tape `o`. -/
def apW (o : Fin 17) : List Bool → Prog 17
  | [] => .prim (.copy o o)
  | b :: w => .seq (.prim (.snoc o b)) (apW o w)

theorem run_apW (o : Fin 17) : ∀ (w : List Bool) (s : St),
    Prog.run (apW o w) s = Function.update s o (s o ++ w)
  | [], s => by simp [apW, Prog.run_prim, Prim.apply]
  | b :: w, s => by
    rw [apW, Prog.run_seq, run_apW o w, Prog.run_prim]
    simp [Prim.apply]

theorem loopFree_apW (o : Fin 17) : ∀ w, (apW o w).LoopFree
  | [] => trivial
  | _ :: w => ⟨trivial, loopFree_apW o w⟩

theorem coinFree_apW (o : Fin 17) : ∀ w, (apW o w).CoinFree
  | [] => rfl
  | b :: w => by
    simp only [Prog.CoinFree, apW, Prog.coinFreeB, Bool.and_eq_true]
    exact ⟨trivial, coinFree_apW o w⟩

theorem wf_apW (o : Fin 17) : ∀ w, (apW o w).WF
  | [] => trivial
  | _ :: w => ⟨trivial, wf_apW o w⟩

/-- **Move a block**: the first `n` bits of tape `4` to the end of tape `16`. -/
def moveB : ℕ → Prog 17
  | 0 => .prim (.copy 16 16)
  | n + 1 => .seq (.seq (.prim (.snocHead 16 4)) (.prim (.tail 4))) (moveB n)

theorem run_moveB : ∀ (n : ℕ) (s : St), Prog.run (moveB n) s =
    Function.update (Function.update s 16 (s 16 ++ (s 4).take n)) 4 ((s 4).drop n)
  | 0, s => by
    funext t; simp [moveB, Prog.run_prim, Prim.apply, Function.update_apply]
    split_ifs <;> simp_all
  | n + 1, s => by
    rw [moveB, Prog.run_seq, run_moveB n, Prog.run_seq, Prog.run_prim, Prog.run_prim]
    funext t
    cases h : s 4 with
    | nil => simp [Prim.apply, Function.update_apply, h]; split_ifs <;> simp_all
    | cons b w =>
      simp [Prim.apply, Function.update_apply, h, List.take_succ_cons]
      split_ifs <;> simp_all

theorem loopFree_moveB : ∀ n, (moveB n).LoopFree
  | 0 => trivial
  | n + 1 => ⟨⟨trivial, trivial⟩, loopFree_moveB n⟩

theorem coinFree_moveB : ∀ n, (moveB n).CoinFree
  | 0 => rfl
  | n + 1 => by
    simp only [Prog.CoinFree, moveB, Prog.coinFreeB, Bool.and_eq_true]
    exact ⟨⟨trivial, trivial⟩, coinFree_moveB n⟩

theorem wf_moveB : ∀ n, (moveB n).WF
  | 0 => trivial
  | n + 1 => ⟨⟨trivial, trivial⟩, wf_moveB n⟩

/-- **The padding chain**: with a copy of the message on tape `15`, `r` tests "is the copy
blank?"; when it is, after `j` dropped bits, append `padBlock q j` to tape `4`. -/
def padCh (q : Params) : ℕ → ℕ → Prog 17
  | _, 0 => .prim (.copy 15 15)
  | j, r + 1 => .ifBlank 15 (apW 4 (padBlock q j)) (.seq (.prim (.tail 15)) (padCh q (j + 1) r))

theorem run_padCh (q : Params) : ∀ (r j : ℕ) (s : St), (s 15).length < r →
    Prog.run (padCh q j r) s =
      Function.update (Function.update s 15 []) 4 (s 4 ++ padBlock q (j + (s 15).length))
  | 0, j, s, h => absurd h (by omega)
  | r + 1, j, s, h => by
    rw [padCh, Prog.run_ifBlank]
    split_ifs with h0
    · rw [run_apW, h0]
      funext t; simp only [Function.update_apply, List.length_nil, Nat.add_zero]
      split_ifs <;> simp_all
    · obtain ⟨b, w, hw⟩ := List.exists_cons_of_ne_nil h0
      rw [hw, List.length_cons] at h
      rw [Prog.run_seq, Prog.run_prim, run_padCh q r (j + 1) _ (by
        simp only [Prim.apply, Function.update_self, hw, List.tail_cons]; omega)]
      funext t
      simp [Prim.apply, Function.update_apply, hw]
      split_ifs <;> simp_all <;> ring_nf

/-- **The padding**: tape `4 := s 4 ++ padBlock q |s 4|` for `|s 4| ≤ L`; tape `15` scratch. -/
def padP (q : Params) : Prog 17 :=
  .seq (.prim (.copy 15 4)) (.seq (padCh q 0 (q.maxLen + 1)) (.prim (.clear 15)))

theorem run_padP (q : Params) (s : St) (hs : (s 4).length ≤ q.maxLen) (h15 : s 15 = []) :
    Prog.run (padP q) s = Function.update s 4 (pad q (s 4)) := by
  rw [padP, Prog.run_seq, Prog.run_seq, Prog.run_prim, run_padCh q _ 0 _ (by
    simp [Prim.apply]; omega), Prog.run_prim]
  funext t
  simp [Prim.apply, Function.update_apply, pad, h15]
  split_ifs <;> simp_all

theorem loopFree_padCh (q : Params) : ∀ r j, (padCh q j r).LoopFree
  | 0, _ => trivial
  | r + 1, j => ⟨loopFree_apW _ _, trivial, loopFree_padCh q r (j + 1)⟩

theorem coinFree_padCh (q : Params) : ∀ r j, (padCh q j r).CoinFree
  | 0, _ => rfl
  | r + 1, j => by
    simp only [Prog.CoinFree, padCh, Prog.coinFreeB, Bool.and_eq_true]
    exact ⟨coinFree_apW _ _, trivial, coinFree_padCh q r (j + 1)⟩

theorem wf_padCh (q : Params) : ∀ r j, (padCh q j r).WF
  | 0, _ => trivial
  | r + 1, j => ⟨wf_apW _ _, trivial, wf_padCh q r (j + 1)⟩

theorem loopFree_padP (q : Params) : (padP q).LoopFree :=
  ⟨trivial, loopFree_padCh q _ _, trivial⟩

theorem coinFree_padP (q : Params) : (padP q).CoinFree := by
  simp only [Prog.CoinFree, padP, Prog.coinFreeB, Bool.and_eq_true]
  exact ⟨trivial, coinFree_padCh q _ _, trivial⟩

theorem wf_padP (q : Params) : (padP q).WF := ⟨trivial, wf_padCh q _ _, trivial⟩


/-! ### Canonical stores -/

/-- A store of the glue with the scratch tapes `7, 8, 12, 13, 14` blank: input `x`, the output
`w` of the hash machine, junk `g`, `Λ`, the remaining message `p`, the flag `a`, the chaining
value `t`, the output `o`, the next hash input `h`, `y`, the copy `c`, the block `b`. -/
def cs2 (x w g l p a t o h y c b : List Bool) : St :=
  ![x, w, g, l, p, a, t, [], [], o, h, y, [], [], [], c, b]

section CS
variable (x w g l p a t o h y c b : List Bool)

theorem clean_cs2 : Clean (cs2 x w g l p a t o h y c b) := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem inputStore_eq : inputStore (0 : Fin 17) x = cs2 x [] [] [] [] [] [] [] [] [] [] [] := by
  funext i; fin_cases i <;> rfl

theorem upd0 (v : List Bool) : Function.update (cs2 x w g l p a t o h y c b) 0 v =
    cs2 v w g l p a t o h y c b := by funext i; fin_cases i <;> rfl
theorem upd1 (v : List Bool) : Function.update (cs2 x w g l p a t o h y c b) 1 v =
    cs2 x v g l p a t o h y c b := by funext i; fin_cases i <;> rfl
theorem upd2 (v : List Bool) : Function.update (cs2 x w g l p a t o h y c b) 2 v =
    cs2 x w v l p a t o h y c b := by funext i; fin_cases i <;> rfl
theorem upd3 (v : List Bool) : Function.update (cs2 x w g l p a t o h y c b) 3 v =
    cs2 x w g v p a t o h y c b := by funext i; fin_cases i <;> rfl
theorem upd4 (v : List Bool) : Function.update (cs2 x w g l p a t o h y c b) 4 v =
    cs2 x w g l v a t o h y c b := by funext i; fin_cases i <;> rfl
theorem upd5 (v : List Bool) : Function.update (cs2 x w g l p a t o h y c b) 5 v =
    cs2 x w g l p v t o h y c b := by funext i; fin_cases i <;> rfl
theorem upd6 (v : List Bool) : Function.update (cs2 x w g l p a t o h y c b) 6 v =
    cs2 x w g l p a v o h y c b := by funext i; fin_cases i <;> rfl
theorem upd7 : Function.update (cs2 x w g l p a t o h y c b) 7 [] =
    cs2 x w g l p a t o h y c b := by funext i; fin_cases i <;> rfl
theorem upd9 (v : List Bool) : Function.update (cs2 x w g l p a t o h y c b) 9 v =
    cs2 x w g l p a t v h y c b := by funext i; fin_cases i <;> rfl
theorem upd10 (v : List Bool) : Function.update (cs2 x w g l p a t o h y c b) 10 v =
    cs2 x w g l p a t o v y c b := by funext i; fin_cases i <;> rfl
theorem upd11 (v : List Bool) : Function.update (cs2 x w g l p a t o h y c b) 11 v =
    cs2 x w g l p a t o h v c b := by funext i; fin_cases i <;> rfl
theorem upd13 : Function.update (cs2 x w g l p a t o h y c b) 13 [] =
    cs2 x w g l p a t o h y c b := by funext i; fin_cases i <;> rfl
theorem upd14 : Function.update (cs2 x w g l p a t o h y c b) 14 [] =
    cs2 x w g l p a t o h y c b := by funext i; fin_cases i <;> rfl
theorem upd15 (v : List Bool) : Function.update (cs2 x w g l p a t o h y c b) 15 v =
    cs2 x w g l p a t o h y v b := by funext i; fin_cases i <;> rfl
theorem upd16 (v : List Bool) : Function.update (cs2 x w g l p a t o h y c b) 16 v =
    cs2 x w g l p a t o h y c v := by funext i; fin_cases i <;> rfl

theorem cs_apW9 (v : List Bool) : Prog.run (apW 9 v) (cs2 x w g l p a t o h y c b) =
    cs2 x w g l p a t (o ++ v) h y c b := by rw [run_apW, upd9]; rfl

theorem cs_moveB (n : ℕ) : Prog.run (moveB n) (cs2 x w g l p a t o h y c b) =
    cs2 x w g l (p.drop n) a t o h y c (b ++ p.take n) := by
  rw [run_moveB, upd16, upd4]; rfl

theorem cs_putW10 (v : List Bool) : Prog.run (Prog.putW 10 v) (cs2 x w g l p a t o h y c b) =
    cs2 x w g l p a t o v y c b := by rw [Prog.run_putW, upd10]

theorem cs_copy116 : Prog.run (.prim (.copy 11 6)) (cs2 x w g l p a t o h y c b) =
    cs2 x w g l p a t o h t c b := by rw [Prog.run_prim, Prim.apply, upd11]; rfl

theorem cs_unfr01 (v r : List Bool) :
    Prog.run (XProg.flat (unfrX 0 1 (by decide))) (cs2 (MultiTapeTM.frame v ++ r) w g l p a t o h y c b) =
      cs2 r (w ++ v) g l p a t o h y c b := by
  rw [run_unfrX 0 1 _ _ v r rfl rfl, upd0, upd1, upd7]; rfl

theorem cs_unfr02 (v r : List Bool) :
    Prog.run (XProg.flat (unfrX 0 2 (by decide))) (cs2 (MultiTapeTM.frame v ++ r) w g l p a t o h y c b) =
      cs2 r w (g ++ v) l p a t o h y c b := by
  rw [run_unfrX 0 2 _ _ v r rfl rfl, upd0, upd2, upd7]; rfl

theorem cs_unfr03 (v r : List Bool) :
    Prog.run (XProg.flat (unfrX 0 3 (by decide))) (cs2 (MultiTapeTM.frame v ++ r) w g l p a t o h y c b) =
      cs2 r w g (l ++ v) p a t o h y c b := by
  rw [run_unfrX 0 3 _ _ v r rfl rfl, upd0, upd3, upd7]; rfl

theorem cs_unfr04 (v r : List Bool) :
    Prog.run (XProg.flat (unfrX 0 4 (by decide))) (cs2 (MultiTapeTM.frame v ++ r) w g l p a t o h y c b) =
      cs2 r w g l (p ++ v) a t o h y c b := by
  rw [run_unfrX 0 4 _ _ v r rfl rfl, upd0, upd4, upd7]; rfl

theorem cs_unfr05 (v r : List Bool) :
    Prog.run (XProg.flat (unfrX 0 5 (by decide))) (cs2 (MultiTapeTM.frame v ++ r) w g l p a t o h y c b) =
      cs2 r w g l p (a ++ v) t o h y c b := by
  rw [run_unfrX 0 5 _ _ v r rfl rfl, upd0, upd5, upd7]; rfl

theorem cs_unfr06 (v r : List Bool) :
    Prog.run (XProg.flat (unfrX 0 6 (by decide))) (cs2 (MultiTapeTM.frame v ++ r) w g l p a t o h y c b) =
      cs2 r w g l p a (t ++ v) o h y c b := by
  rw [run_unfrX 0 6 _ _ v r rfl rfl, upd0, upd6, upd7]; rfl

theorem cs_unfr16 (v r : List Bool) :
    Prog.run (XProg.flat (unfrX 1 6 (by decide)))
      (cs2 x (MultiTapeTM.frame v ++ r) g l p a t o h y c b) = cs2 x r g l p a (t ++ v) o h y c b := by
  rw [run_unfrX 1 6 _ _ v r rfl rfl, upd1, upd6, upd7]; rfl

theorem run_appY : Prog.run (Prog.map (eA 11 16) MLoop.appP) (cs2 x w g l p a t o h y c b) =
    cs2 x w g l p a t o h (y ++ b) c b := by
  rw [MLoop.run_map_appP (by decide)]
  funext i; fin_cases i <;> rfl

end CS

theorem cs_appFr {x w g l p a t o h y c b : List Bool} (r j : Fin 17) (hj : Function.Injective (eA r 12)) (hr7 : r ≠ 7) (hr8 : r ≠ 8) :
    Prog.run (XProg.flat (appFr r j hj)) (cs2 x w g l p a t o h y c b) =
      Function.update (cs2 x w g l p a t o h y c b) r
        (cs2 x w g l p a t o h y c b r ++ MultiTapeTM.frame (cs2 x w g l p a t o h y c b j)) :=
  run_appFr r j hj hr7 hr8 _ (clean_cs2 ..)


/-! ### The advance step -/

section Glue

variable (q : Params) (pwh : List Bool)

/-- The state word of the loop: `encodeTuple [u, Λ, P, a, t]` (next hash input, system
parameter, remaining padded message, flag, chaining value). -/
def stW (u l p a t : List Bool) : List Bool := encodeTuple [u, l, p, a, t]

/-- The state word without its first frame: `encodeTuple [Λ, P, a, t]`. -/
def stR (l p a t : List Bool) : List Bool := encodeTuple [l, p, a, t]

theorem stW_eq (u l p a t : List Bool) : stW u l p a t = MultiTapeTM.frame u ++ stR l p a t := rfl

/-- The hash input `encodeTuple [pw_h, Λ, x]`. -/
def hin (l x : List Bool) : List Bool := encodeTuple [pwh, l, x]

/-- **The state after an advance**: idle (`a = [false]`) when no message is left, otherwise the
next block is taken and the hash input `encodeTuple [pw_h, Λ, t ‖ block]` prepared
(`a = [true]`). -/
def advW (l p t : List Bool) : List Bool :=
  if p = [] then stW [] l [] [false] t
  else stW (hin pwh l (t ++ p.take q.blockLen)) l (p.drop q.blockLen) [true] t

/-- The idle branch of the advance. -/
def emptyB : XProg 17 :=
  .seq (.prog (apW 9 [false])) <| .seq (appFr 9 3 (by decide)) <|
  .seq (.prog (apW 9 [false, true, false, false])) (appFr 9 6 (by decide))

/-- The active branch of the advance. -/
def fullB : XProg 17 :=
  .seq (.prog (moveB q.blockLen)) <|
  .seq (.prog (Prog.putW 10 (MultiTapeTM.frame pwh))) <|
  .seq (appFr 10 3 (by decide)) <|
  .seq (.prog (.prim (.copy 11 6))) <|
  .seq (.frame ⟨eA 11 16, by decide⟩ (.prog MLoop.appP)) <|
  .seq (appFr 10 11 (by decide)) <|
  .seq (appFr 9 10 (by decide)) <|
  .seq (appFr 9 3 (by decide)) <|
  .seq (appFr 9 4 (by decide)) <|
  .seq (.prog (apW 9 [true, true, false])) (appFr 9 6 (by decide))

/-- **The advance**: write `advW Λ P t` on tape `9`. -/
def advB : XProg 17 := .ifBlank 4 (emptyB) (fullB q pwh)

theorem run_advB (x w g l p a t : List Bool) :
    Prog.run (XProg.flat (advB q pwh)) (cs2 x w g l p a t [] [] [] [] []) 9 = advW q pwh l p t := by
  simp only [advB, XProg.flat, Prog.run_ifBlank]
  by_cases hp : p = []
  · have e : cs2 x w g l p a t [] [] [] [] [] 4 = [] := hp
    rw [if_pos e, advW, if_pos hp]
    simp only [emptyB, XProg.flat, Prog.run_seq]
    rw [cs_apW9, cs_appFr 9 3 _ (by decide) (by decide), upd9, cs_apW9,
      cs_appFr 9 6 _ (by decide) (by decide), upd9]
    simp [cs2, stW, Prog.encodeTuple_cons, Prog.encodeTuple_nil, MultiTapeTM.frame]
  · have e : cs2 x w g l p a t [] [] [] [] [] 4 ≠ [] := hp
    rw [if_neg e, advW, if_neg hp]
    simp only [fullB, XProg.flat, Prog.run_seq, Function.Embedding.coeFn_mk]
    rw [cs_moveB, cs_putW10, cs_appFr 10 3 _ (by decide) (by decide), upd10, cs_copy116, run_appY,
      cs_appFr 10 11 _ (by decide) (by decide), upd10,
      cs_appFr 9 10 _ (by decide) (by decide), upd9,
      cs_appFr 9 3 _ (by decide) (by decide), upd9,
      cs_appFr 9 4 _ (by decide) (by decide), upd9, cs_apW9,
      cs_appFr 9 6 _ (by decide) (by decide), upd9]
    simp [cs2, stW, hin, Prog.encodeTuple_cons, Prog.encodeTuple_nil, MultiTapeTM.frame]

/-- Parse the first three frames of the input: `w`, `Λ`, `P`. -/
def parse4 : XProg 17 :=
  .seq (unfrX 0 1 (by decide)) <| .seq (unfrX 0 3 (by decide)) (unfrX 0 4 (by decide))

/-- The first round: `t := IV`, `P := pad P`. -/
def initB : XProg 17 := .prog (.seq (Prog.putW 6 q.iv) (padP q))

/-- The later rounds: parse the flag; if it is set, the new chaining value is the hash output
`w = frame t'`, otherwise keep `t`. -/
def restB : XProg 17 :=
  .seq (unfrX 0 5 (by decide)) <|
    .ifBit 5 (.seq (unfrX 0 2 (by decide)) (unfrX 1 6 (by decide))) (unfrX 0 6 (by decide))

/-- **The glue program of the Merkle–Damgård loop.** -/
def rProg : XProg 17 := .seq parse4 (.seq (.ifBlank 0 (initB q) restB) (advB q pwh))

theorem run_parse4 (w l p r : List Bool) :
    Prog.run (XProg.flat parse4) (inputStore 0 (MultiTapeTM.frame w ++
      (MultiTapeTM.frame l ++ (MultiTapeTM.frame p ++ r)))) =
      cs2 r w [] l p [] [] [] [] [] [] [] := by
  simp only [parse4, XProg.flat, Prog.run_seq]
  rw [inputStore_eq, cs_unfr01, cs_unfr03, cs_unfr04]
  simp

/-- **The first round** (on `frame w ++ encodeTuple [Λ, M]`, `|M| ≤ L`). -/
theorem run_rProg_init (w l M : List Bool) (hM : M.length ≤ q.maxLen) :
    Prog.run (XProg.flat (rProg q pwh))
      (inputStore 0 (MultiTapeTM.frame w ++ encodeTuple [l, M])) 9 = advW q pwh l (pad q M) q.iv := by
  simp only [rProg, XProg.flat, Prog.run_seq, Prog.encodeTuple_cons, Prog.encodeTuple_nil]
  rw [run_parse4, Prog.run_ifBlank,
    if_pos (show cs2 [] w [] l M [] [] [] [] [] [] [] 0 = [] from rfl)]
  simp only [initB, XProg.flat, Prog.run_seq]
  rw [Prog.run_putW, upd6, run_padP q _ hM rfl, upd4]
  exact run_advB q pwh _ _ _ _ _ _ _

/-- **An active round** (the hash output is `frame t'`). -/
theorem run_rProg_act (t' l p t : List Bool) :
    Prog.run (XProg.flat (rProg q pwh))
      (inputStore 0 (MultiTapeTM.frame (MultiTapeTM.frame t') ++ stR l p [true] t)) 9 =
      advW q pwh l p t' := by
  simp only [rProg, XProg.flat, Prog.run_seq, stR, Prog.encodeTuple_cons, Prog.encodeTuple_nil,
    List.append_nil]
  rw [run_parse4, Prog.run_ifBlank, if_neg (by simp [cs2, MultiTapeTM.frame])]
  simp only [restB, XProg.flat, Prog.run_seq, Prog.run_ifBit]
  rw [show MultiTapeTM.frame t = MultiTapeTM.frame t ++ [] by simp, cs_unfr05,
    if_pos (show hd (cs2 _ _ _ _ _ ([] ++ [true]) _ _ _ _ _ _ 5) = true from rfl),
    cs_unfr02, show MultiTapeTM.frame t' = MultiTapeTM.frame t' ++ [] by simp, cs_unfr16]
  simpa using run_advB q pwh _ _ _ _ _ _ _

/-- **An idle round.** -/
theorem run_rProg_idle (w l p t : List Bool) :
    Prog.run (XProg.flat (rProg q pwh))
      (inputStore 0 (MultiTapeTM.frame w ++ stR l p [false] t)) 9 = advW q pwh l p t := by
  simp only [rProg, XProg.flat, Prog.run_seq, stR, Prog.encodeTuple_cons, Prog.encodeTuple_nil,
    List.append_nil]
  rw [run_parse4, Prog.run_ifBlank, if_neg (by simp [cs2, MultiTapeTM.frame])]
  simp only [restB, XProg.flat, Prog.run_seq, Prog.run_ifBit]
  rw [show MultiTapeTM.frame t = MultiTapeTM.frame t ++ [] by simp, cs_unfr05,
    if_neg (by simp [hd, cs2]),
    cs_unfr06]
  simpa using run_advB q pwh _ _ _ _ _ _ _

/-- **The final program**: from the state word `encodeTuple [u, Λ, P, a, t]`, output `frame t`. -/
def qProg : XProg 17 :=
  .seq (unfrX 0 2 (by decide)) <| .seq (unfrX 0 2 (by decide)) <| .seq (unfrX 0 2 (by decide)) <|
  .seq (unfrX 0 2 (by decide)) <| .seq (unfrX 0 6 (by decide)) (appFr 9 6 (by decide))

theorem run_qProg (u l p a t : List Bool) :
    Prog.run (XProg.flat qProg) (inputStore 0 (stW u l p a t)) 9 = MultiTapeTM.frame t := by
  simp only [qProg, XProg.flat, Prog.run_seq, stW, Prog.encodeTuple_cons, Prog.encodeTuple_nil]
  rw [inputStore_eq, cs_unfr02, cs_unfr02, cs_unfr02, cs_unfr02, cs_unfr06,
    cs_appFr 9 6 _ (by decide) (by decide), upd9]
  simp [cs2]

/-! ### Well-formedness, coin-freeness, clocks -/

theorem wf_rProg : (rProg q pwh).WF :=
  ⟨⟨wf_unfrX .., wf_unfrX .., wf_unfrX ..⟩,
    ⟨⟨⟨Prog.wf_putW _ _, wf_padP q⟩, wf_unfrX .., ⟨wf_unfrX .., wf_unfrX ..⟩, wf_unfrX ..⟩,
      ⟨wf_apW _ _, wf_appFr .., wf_apW _ _, wf_appFr ..⟩,
      ⟨wf_moveB _, Prog.wf_putW _ _, wf_appFr .., trivial, MLoop.wf_appP, wf_appFr ..,
        wf_appFr .., wf_appFr .., wf_appFr .., wf_apW _ _, wf_appFr ..⟩⟩⟩

theorem wf_qProg : qProg.WF :=
  ⟨wf_unfrX .., wf_unfrX .., wf_unfrX .., wf_unfrX .., wf_unfrX .., wf_appFr ..⟩

theorem coinFree_rProg : (rProg q pwh).CoinFree := by
  have h1 := coinFree_apW 9 [false]
  have h2 := coinFree_apW 9 [false, true, false, false]
  have h3 := coinFree_apW 9 [true, true, false]
  have h4 := coinFree_moveB q.blockLen
  have h5 := Prog.coinFree_putW (10 : Fin 17) (MultiTapeTM.frame pwh)
  have h6 := Prog.coinFree_putW (6 : Fin 17) q.iv
  have h7 := coinFree_padP q
  simp only [Prog.CoinFree] at h1 h2 h3 h4 h5 h6 h7
  have h8 := Prog.coinFree_unfrP
  have h9 := Prog.coinFree_frP
  have h10 := MLoop.coinFree_appP
  simp only [Prog.CoinFree] at h8 h9 h10
  simp [XProg.CoinFree, rProg, parse4, initB, restB, advB, emptyB, fullB, unfrX, appFr,
    XProg.coinFreeB, Prog.coinFreeB, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]

theorem coinFree_qProg : qProg.CoinFree := rfl

theorem p2_lf (p : Prog 17) (hp : p.LoopFree) : ∃ A B, P2 (.prog p) A B := ⟨_, _, p2_loopFree p hp⟩

theorem p2_rProg : ∃ A B, P2 (rProg q pwh) A B := by
  obtain ⟨A, B, hA⟩ := p2_appFr
  have hU := p2_unfrX
  obtain ⟨_, _, i1⟩ := p2_lf (.seq (Prog.putW 6 q.iv) (padP q)) ⟨Prog.loopFree_putW _ _, loopFree_padP q⟩
  obtain ⟨_, _, e1⟩ := p2_lf (apW 9 [false]) (loopFree_apW _ _)
  obtain ⟨_, _, e2⟩ := p2_lf (apW 9 [false, true, false, false]) (loopFree_apW _ _)
  obtain ⟨_, _, e3⟩ := p2_lf (apW 9 [true, true, false]) (loopFree_apW _ _)
  obtain ⟨_, _, f1⟩ := p2_lf (moveB q.blockLen) (loopFree_moveB _)
  obtain ⟨_, _, f2⟩ := p2_lf (Prog.putW 10 (MultiTapeTM.frame pwh)) (Prog.loopFree_putW _ _)
  have hP := (hU 0 1 (by decide)).seq ((hU 0 3 (by decide)).seq (hU 0 4 (by decide)))
  have hR := (hU 0 5 (by decide)).seq (P2.ifBit (i := 5) ((hU 0 2 (by decide)).seq
    (hU 1 6 (by decide))) (hU 0 6 (by decide)))
  have hE := e1.seq ((hA 9 3 (by decide)).seq (e2.seq (hA 9 6 (by decide))))
  have hF := f1.seq (f2.seq ((hA 10 3 (by decide)).seq ((p2_prim (.copy 11 6)).seq
    ((P2.frame ⟨eA 11 16, by decide⟩ p2_appP (by norm_num)).seq ((hA 10 11 (by decide)).seq
    ((hA 9 10 (by decide)).seq ((hA 9 3 (by decide)).seq ((hA 9 4 (by decide)).seq
    (e3.seq (hA 9 6 (by decide)))))))))))
  exact ⟨_, _, hP.seq ((P2.ifBlank (i := 0) i1 hR).seq (P2.ifBlank (i := 4) hE hF))⟩

theorem p2_qProg : ∃ A B, P2 qProg A B := by
  obtain ⟨A, B, hA⟩ := p2_appFr
  have hU := p2_unfrX
  exact ⟨_, _, (hU 0 2 (by decide)).seq ((hU 0 2 (by decide)).seq ((hU 0 2 (by decide)).seq
    ((hU 0 2 (by decide)).seq ((hU 0 6 (by decide)).seq (hA 9 6 (by decide))))))⟩

end Glue

end Foundations.MerkleDamgard.MDL
