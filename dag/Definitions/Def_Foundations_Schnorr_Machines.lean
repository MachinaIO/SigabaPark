import Definitions.Def_Foundations_DH_Machines
import Definitions.Def_Foundations_Impl_Schnorr
import Mathlib.FieldTheory.Finite.Basic
import SigabaNeoStd.Machines.Prog.LoadB

/-!
# Explicit machines for Schnorr's Sigma protocol in `Z_p^*`

Boneh–Shoup (v0.6), Section 19.1 (Fig. 19.1, p. 756) and Examples 19.1–19.3 (pp. 773–774): the
five algorithms `P₁`, `P₂`, `V`, `Ext`, `Sim` of Schnorr's Sigma protocol over the order-`q`
subgroup `⟨g⟩` of `Z_p^*`, as tape programs, with the output laws `Schnorr.Laws P p t` of
`Def_Foundations_Impl_Schnorr` (`SchnorrImpl.laws`) and a polynomial cost (`SchnorrImpl.cost_le`).
Together they prove `Foundations.Schnorr.machines_exist` (`machines_exist`).

It reuses the Diffie–Hellman machines file (`Def_Foundations_DH_Machines`: the coins `coinsP`, the
parser `unframeN`, the register constants `DHImpl.Qw/ONEw/Mw/Gw`, `map_coins`, `out1_of_run`,
`out2_of_run`) and the modular-arithmetic kit (`Def_Foundations_ModArith`: `addModP`, `mulModP`,
`powModP`) together with the comparator `ltP` of `SigabaNeoStd.Machines.Prog.Words`.

## Encodings

`w = P.width = ⌊log₂ p⌋ + 1`, `S = Sw P = ⌊log₂ q⌋ + 1`; group elements are `grp P u = toBits w u`,
exponents `sc P a = toBits S a`; registers have `W = w + 1` bits (`2p ≤ 2^W`), exponent words and
challenges are zero-padded to `W` bits where they are added or compared (`pad`).

## The machines (42 tapes; `0` input, `1` output, `2` coins, `3 … 9` the constants
`q, 1, p, g, q − 1, q − 2, p − 2`, `10 … 18` registers, `19 … 41` scratch)

Each is `machB t setup core post n` = `XProg.toMachineB (mprog …) 0 1 n`: the **bounded loader**
copies at most `n + 1 = nIn + 1` input bits, then `t` fair coins, a loop-free `setup` (constants and
input parsing), an arithmetic `core` (placed `ModArith` programs), a loop-free `post`. With the
bounded loader the machine runs within its clock on **every** input (`run_machB`), which the
verifier needs: it must reject malformed words of any length.

* `P₁`: `α_t := R mod q`, `u_t := g^{α_t} mod p`; output `(u_t, α_t)` (`out_P1`).
* `P₂`: `α_z := (α_t + (α · c mod q)) mod q` (`out_core_P2`).
* `V`: parse `y`; parse `t` and `z` with **checked parsing** `chkN` (raise the flag tape `14` unless
  the frame has exactly `w`, resp. `S`, bits; `frame_of_chkN`, `frame_take_inj`: frames are
  prefix-free, so a truncated input cannot pass); compute `[t < p]`, `[z < q]` (`ltP`),
  `g^z mod p`, `t · y^c mod p` and accept iff the flag is clear, both comparisons hold and the two
  powers are equal (`out_V`: the output is `[decide (Acc …)]` on every `t`, `z`).
* `Ext`: `Δα := α_z + (q − 1) α_z'`, `Δc := c + (q − 1) c'`, `Δc⁻¹ := Δc^{q−2}` (Fermat, `powModP`
  modulo `q`), output `Δα · Δc⁻¹ mod q` (`out_core_E`, `ext_value`; `Δc ≠ 0` since `2^ℓ ≤ q`).
* `Sim`: `α_z := R mod q`, `u_t := g^{α_z} · (y^c)^{p−2} mod p` (Fermat inverse modulo `p`;
  `out_core_S`, `sim_value`); output `(u_t, α_z)`.

The coins read as a number and reduced mod `q` are `NumberKit.expSampler q t` (`DHImpl.map_coins`).
`V` and `Ext` draw no coins and are deterministic machines (`deterministic_machB`).

## Cost

Clock `clockB n A B ≤ 8018 Y^4` (`timeBound_le_mprog`: loop-free parts by primitive count, the core
by the `NoGrow` bound `tbC (L+1)^tbD` with `tbC ≤ 8000`, `tbD ≤ 4`) and description length
`≤ 1038 · 3^42 · Z²` (states `size + n + 5`), with `n = nIn`, `A = Abd`, `B = Bbd`. With
`X = w + t + λ + ℓ + 1`: `Y = 160 X`, `Z = 70000 X`, so `SigmaProtocol.cost ≤ costC · X^4` with
`costC = 5 · 8018 · 160^4 + 5 · 1038 · 3^42 · 70000^2` and degree `4` (`cost_le`). The constant is
dominated by the description length of a 42-tape machine; it is not optimized.
-/

set_option linter.unusedSimpArgs false

namespace Foundations.SchnorrM

open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo Cslib Turing
open SigabaNeo.Tape.Prog
open Foundations.DHM
open scoped ENNReal

variable {k : ℕ}

/-! ### Output and checked parsing -/

/-- Frame `w` bits of tape `a` onto the end of tape `o`. -/
def outG (o a : Fin k) (w : ℕ) : Prog k := NumberKit.frameMoveN o a w ⨾ NumberKit.emitW o [false]

theorem run_outG {o a : Fin k} (ha : a ≠ o) (w : ℕ) (t : Store k) (hw : w ≤ (t a).length) :
    run (outG o a w) t = Function.update (Function.update t o (t o ++ MultiTapeTM.frame ((t a).take w)))
      a ((t a).drop w) := by
  rw [outG, run_seq, NumberKit.run_frameMoveN ha.symm w t hw, NumberKit.run_emitW]
  funext i
  by_cases hi : i = o
  · subst hi; simp [ha.symm, NumberKit.frame_eq]
  · by_cases hia : i = a
    · subst hia; simp [hi]
    · simp [hi, hia]

theorem lf_outG (o a : Fin k) (w : ℕ) : (outG o a w).LoopFree :=
  ⟨lf_frameMoveN _ _ _, lf_emitW _ _⟩
theorem cf_outG (o a : Fin k) (w : ℕ) : (outG o a w).CoinFree := by
  have h1 := NumberKit.coinFree_frameMoveN o a w
  have h2 := NumberKit.coinFree_emitW o [false]
  simp only [outG, Prog.CoinFree, Prog.coinFreeB, Bool.and_eq_true] at *
  exact ⟨h1, h2⟩
theorem wf_outG (o a : Fin k) (w : ℕ) : (outG o a w).WF :=
  ⟨NumberKit.wf_frameMoveN _ _ _, NumberKit.wf_emitW _ _⟩
theorem pcount_outG (o a : Fin k) (w : ℕ) : pcount (outG o a w) = 3 * w + 3 := by
  simp only [outG, pcount, pcount_frameMoveN, pcount_emitW, List.length_singleton]

/-- Read one payload bit of a frame from `x` onto the end of `o` if its marker is `1`, otherwise
raise the flag `f`. -/
def chkBit (o x f : Fin k) : Prog k :=
  .ifBit x (.seq (.prim (.tail x)) (.seq (.prim (.snocHead o x)) (.prim (.tail x))))
    (.prim (.snoc f true))

/-- Consume the end marker `0` of a frame from `x`, otherwise raise the flag `f`. -/
def chkEnd (x f : Fin k) : Prog k :=
  .ifBit x (.prim (.snoc f true)) (.ifBlank x (.prim (.snoc f true)) (.prim (.tail x)))

/-- **Checked parsing** of a frame of exactly `m` bits from `x` onto the end of `o`: the flag `f`
is raised unless `x` starts with `frame u` for some `u` of length `m`. -/
def chkN (o x f : Fin k) : ℕ → Prog k
  | 0 => chkEnd x f
  | m + 1 => .seq (chkBit o x f) (chkN o x f m)

section Chk

variable {o x f : Fin k}

theorem run_chkN (hox : o ≠ x) : ∀ (u r : List Bool) (s : Store k),
    s x = MultiTapeTM.frame u ++ r →
    Prog.run (chkN o x f u.length) s = Function.update (Function.update s o (s o ++ u)) x r
  | [], r, s, h => by
    rw [NumberKit.frame_eq] at h
    simp only [List.length_nil, chkN, chkEnd, run_ifBit, run_ifBlank, run_prim, Prim.apply, h,
      NumberKit.frameBody, List.flatMap_nil, List.nil_append, List.cons_append, hd,
      List.headD_cons, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, List.tail_cons]
    funext i
    by_cases hi : i = x
    · subst hi; simp
    · by_cases ho : i = o
      · subst ho; simp [hi]
      · simp [hi, ho]
  | b :: u, r, s, h => by
    rw [NumberKit.frame_eq] at h
    simp only [List.length_cons, chkN, chkBit, run_seq, run_ifBit, run_prim, Prim.apply, h,
      NumberKit.frameBody, List.flatMap_cons, List.cons_append, List.singleton_append, hd,
      List.headD_cons, ↓reduceIte]
    rw [run_chkN hox u r _ (by simp [hox.symm, NumberKit.frameBody, NumberKit.frame_eq])]
    funext i
    by_cases hi : i = x
    · subst hi; simp
    · by_cases ho : i = o
      · subst ho; simp [hox, h, NumberKit.frameBody]
      · simp [hi, ho]

theorem chkN_flag (hfo : f ≠ o) (hfx : f ≠ x) : ∀ (m : ℕ) (s : Store k),
    ∃ e, Prog.run (chkN o x f m) s f = s f ++ e
  | 0, s => by
    simp only [chkN, chkEnd, run_ifBit, run_ifBlank, run_prim, Prim.apply]
    split_ifs
    · exact ⟨[true], by simp⟩
    · exact ⟨[true], by simp⟩
    · exact ⟨[], by simp [hfx]⟩
  | m + 1, s => by
    simp only [chkN, chkBit, run_seq, run_ifBit, run_prim, Prim.apply]
    split_ifs
    · obtain ⟨e, he⟩ := chkN_flag hfo hfx m (Function.update (Function.update
        (Function.update s x (s x).tail) o
        (Function.update s x (s x).tail o ++ (Function.update s x (s x).tail x).take 1)) x
        (Function.update (Function.update s x (s x).tail) o
          (Function.update s x (s x).tail o ++ (Function.update s x (s x).tail x).take 1) x).tail)
      exact ⟨e, by rw [he]; simp [hfo, hfx]⟩
    · obtain ⟨e, he⟩ := chkN_flag hfo hfx m (Function.update s f (s f ++ [true]))
      exact ⟨true :: e, by rw [he]; simp⟩

/-- **A clear flag certifies the frame**: if `f` is blank before and after `chkN … m`, then `x`
started with `frame u ++ r` for some `u` of length `m`. -/
theorem frame_of_chkN (hox : o ≠ x) (hfo : f ≠ o) (hfx : f ≠ x) : ∀ (m : ℕ) (s : Store k), s f = [] →
    Prog.run (chkN o x f m) s f = [] → ∃ u r, u.length = m ∧ s x = MultiTapeTM.frame u ++ r
  | 0, s, hf, h => by
    simp only [chkN, chkEnd, run_ifBit, run_ifBlank, run_prim, Prim.apply] at h
    split_ifs at h with h1 h2
    · simp at h
    · simp at h
    · obtain ⟨b, r, hbr⟩ := List.exists_cons_of_ne_nil h2
      have hb : b = false := by
        rw [hbr] at h1; simpa [hd] using h1
      subst hb
      exact ⟨[], r, rfl, by rw [hbr, NumberKit.frame_eq]; rfl⟩
  | m + 1, s, hf, h => by
    simp only [chkN, chkBit, run_seq, run_ifBit, run_prim, Prim.apply] at h
    split_ifs at h with h1
    · set s' := Function.update (Function.update (Function.update s x (s x).tail) o
        (Function.update s x (s x).tail o ++ (Function.update s x (s x).tail x).take 1)) x
        (Function.update (Function.update s x (s x).tail) o
          (Function.update s x (s x).tail o ++ (Function.update s x (s x).tail x).take 1) x).tail
        with hs'
      have hf' : s' f = [] := by simp [hs', hfo, hfx, hf]
      obtain ⟨u, r, hu, hur⟩ := frame_of_chkN hox hfo hfx m s' hf' h
      have hx' : s' x = (s x).tail.tail := by simp [hs', hox.symm]
      rw [hx'] at hur
      obtain ⟨c, rest, hcr⟩ := List.exists_cons_of_ne_nil (show s x ≠ [] by
        intro h0; rw [h0] at h1; simp [hd] at h1)
      rw [hcr] at h1 hur
      have hc : c = true := by simpa [hd] using h1
      subst hc
      obtain ⟨b, rest', hbr⟩ := List.exists_cons_of_ne_nil (show rest ≠ [] by
        intro h0; rw [h0] at hur; simp [NumberKit.frame_eq] at hur)
      rw [hbr] at hur
      simp only [List.tail_cons] at hur
      refine ⟨b :: u, r, by simp [hu], ?_⟩
      rw [hcr, hbr, hur, NumberKit.frame_eq, NumberKit.frame_eq]
      simp [NumberKit.frameBody]
    · obtain ⟨e, he⟩ := chkN_flag hfo hfx m (Function.update s f (s f ++ [true]))
      rw [he] at h
      simp at h

theorem chkN_other {j : Fin k} (hjo : j ≠ o) (hjx : j ≠ x) (hjf : j ≠ f) :
    ∀ (m : ℕ) (s : Store k), Prog.run (chkN o x f m) s j = s j
  | 0, s => by
    simp only [chkN, chkEnd, run_ifBit, run_ifBlank, run_prim, Prim.apply]
    split_ifs <;> simp [hjx, hjf]
  | m + 1, s => by
    simp only [chkN, chkBit, run_seq, run_ifBit, run_prim, Prim.apply]
    split_ifs
    · rw [chkN_other hjo hjx hjf m]; simp [hjo, hjx]
    · rw [chkN_other hjo hjx hjf m]; simp [hjf]

theorem frame_of_chkN' (hox : o ≠ x) (hfo : f ≠ o) (hfx : f ≠ x) (m : ℕ) (s : Store k)
    (h : Prog.run (chkN o x f m) s f = []) (hf : s f = []) :
    ∃ u r, u.length = m ∧ s x = MultiTapeTM.frame u ++ r :=
  frame_of_chkN hox hfo hfx m s hf h

end Chk

theorem lf_chkN (o x f : Fin k) : ∀ m, (chkN o x f m).LoopFree
  | 0 => ⟨trivial, trivial, trivial⟩
  | m + 1 => ⟨⟨⟨trivial, trivial, trivial⟩, trivial⟩, lf_chkN o x f m⟩

theorem pcount_chkN (o x f : Fin k) : ∀ m, pcount (chkN o x f m) = 5 * m + 5
  | 0 => rfl
  | m + 1 => by simp only [chkN, chkBit, pcount, pcount_chkN o x f m]; ring

theorem cf_chkN (o x f : Fin k) : ∀ m, (chkN o x f m).CoinFree
  | 0 => rfl
  | m + 1 => by simpa [Prog.CoinFree, chkN, chkBit, Prog.coinFreeB] using cf_chkN o x f m

theorem wf_chkN (o x f : Fin k) : ∀ m, (chkN o x f m).WF
  | 0 => ⟨trivial, trivial, trivial⟩
  | m + 1 => ⟨⟨⟨trivial, trivial, trivial⟩, trivial⟩, wf_chkN o x f m⟩

/-- Frames are prefix-free: a frame read off a prefix of `frame u' ++ r'` is `frame u'`. -/
theorem frame_take_inj : ∀ (u u' r r' : List Bool) (K : ℕ),
    MultiTapeTM.frame u ++ r = (MultiTapeTM.frame u' ++ r').take K → u = u'
  | [], [], _, _, _, _ => rfl
  | [], b :: u', r, r', K, h => by
    rw [NumberKit.frame_eq, NumberKit.frame_eq] at h
    cases K with
    | zero => simp at h
    | succ K => simp [NumberKit.frameBody] at h
  | b :: u, [], r, r', K, h => by
    rw [NumberKit.frame_eq, NumberKit.frame_eq] at h
    cases K with
    | zero => simp [NumberKit.frameBody] at h
    | succ K => simp [NumberKit.frameBody] at h
  | b :: u, b' :: u', r, r', K, h => by
    rw [NumberKit.frame_eq, NumberKit.frame_eq] at h
    match K with
    | 0 => simp [NumberKit.frameBody] at h
    | 1 => simp [NumberKit.frameBody] at h
    | K + 2 =>
      simp only [NumberKit.frameBody, List.flatMap_cons, List.cons_append, List.singleton_append,
        List.take_succ_cons, List.cons.injEq, true_and] at h
      obtain ⟨hb, h⟩ := h
      subst hb
      have := frame_take_inj u u' r r' K (by rw [NumberKit.frame_eq, NumberKit.frame_eq]; exact h)
      rw [this]

/-! ### Machines: coins, a loop-free setup, an arithmetic core, a loop-free output, 42 tapes -/

/-- The shape of the machines: draw `t` coins onto tape `2` (helper tape `19`), run the loop-free
`setup`, the arithmetic `core`, the loop-free `post`; 42 tapes, input on `0`, output on `1`. -/
def mprog (t : ℕ) (setup core post : Prog 42) : Prog 42 :=
  (coinsP 2 19 t ⨾ setup) ⨾ (core ⨾ post)

/-- The machine of `mprog t setup core post` with the bounded loader for inputs of at most `n`
bits (`XProg.toMachineB`): it runs within its clock on every input. -/
noncomputable def machB (t : ℕ) (setup core post : Prog 42) (n : ℕ) : Machine :=
  XProg.toMachineB (.prog (mprog t setup core post)) 0 1 n

/-- The hypotheses on the pieces of a machine. -/
structure Shape (t : ℕ) (setup core post : Prog 42) (A B : ℕ) : Prop where
  lf_setup : setup.LoopFree
  cf_setup : setup.CoinFree
  wf_setup : setup.WF
  ng_core : core.NoGrow
  wf_core : core.WF
  tbC_core : tbC core ≤ 8000
  tbD_core : tbD core ≤ 4
  lf_post : post.LoopFree
  cf_post : post.CoinFree
  wf_post : post.WF
  pc_pre : 3 * t + 1 + pcount setup ≤ A
  pc_post : pcount post ≤ B

theorem timeBound_le_mprog {t : ℕ} {setup core post : Prog 42} {A B : ℕ}
    (h : Shape t setup core post A B) (n : ℕ) :
    timeBound (mprog t setup core post) n ≤
        A * (2 * (n + A) + 5) + 8000 * (n + A + 1) ^ 4 + B * (2 * (n + A + B) + 5) ∧
      lenBound (mprog t setup core post) n ≤ n + A + B := by
  have hlf : (coinsP 2 19 t ⨾ setup).LoopFree := ⟨lf_coinsP _ _ t, h.lf_setup⟩
  have hpc : pcount (coinsP (2 : Fin 42) 19 t ⨾ setup) ≤ A := by
    simp only [pcount, pcount_coinsP]; exact h.pc_pre
  have t1 := timeBound_le_pcount _ hlf n
  have l1 := lenBound_le_pcount _ hlf n
  set L1 := lenBound (coinsP (2 : Fin 42) 19 t ⨾ setup) n
  have t2 := timeBound_le core h.ng_core L1
  have l2 := lenBound_eq core h.ng_core L1
  have t3 := timeBound_le_pcount post h.lf_post L1
  have l3 := lenBound_le_pcount post h.lf_post L1
  have hL1 : L1 ≤ n + A := by omega
  have hpost := h.pc_post
  have e1 : timeBound (mprog t setup core post) n =
      timeBound (coinsP 2 19 t ⨾ setup) n + (timeBound core L1 + timeBound post (lenBound core L1)) :=
    rfl
  have e2 : lenBound (mprog t setup core post) n = lenBound post (lenBound core L1) := rfl
  rw [l2] at e1 e2
  refine ⟨?_, by omega⟩
  rw [e1]
  have a1 : pcount (coinsP (2 : Fin 42) 19 t ⨾ setup) *
      (2 * (n + pcount (coinsP (2 : Fin 42) 19 t ⨾ setup)) + 5) ≤ A * (2 * (n + A) + 5) :=
    Nat.mul_le_mul hpc (by omega)
  have a2 : tbC core * (L1 + 1) ^ tbD core ≤ 8000 * (n + A + 1) ^ 4 :=
    Nat.mul_le_mul h.tbC_core ((Nat.pow_le_pow_left (by omega) _).trans
      (Nat.pow_le_pow_right (by omega) h.tbD_core))
  have a3 : pcount post * (2 * (L1 + pcount post) + 5) ≤ B * (2 * (n + A + B) + 5) :=
    Nat.mul_le_mul hpost (by omega)
  omega

/-- **The output law of the machines, on every input**: the bounded loader keeps the first
`n + 1` input bits, the `t` coins `u` are drawn onto tape `2`, then the program is
deterministic. -/
theorem run_machB {t : ℕ} {setup core post : Prog 42} {A B : ℕ} (h : Shape t setup core post A B)
    (n : ℕ) (x : List Bool) :
    (machB t setup core post n).run x = (BitString.uniformList t).map fun u =>
      run post (run core (run setup (Function.update (inputStore 0 (x.take (n + 1))) 2 u))) 1 := by
  have hwf : (XProg.prog (mprog t setup core post)).WF :=
    ⟨⟨wf_coinsP _ _ t, h.wf_setup⟩, h.wf_core, h.wf_post⟩
  rw [machB, XProg.run_toMachineB _ hwf]
  change (Prog.law (mprog t setup core post) (inputStore 0 (x.take (n + 1)))).map _ = _
  have hcp : (core ⨾ post).CoinFree := by
    have := coinFree_of_noGrow h.ng_core
    have := h.cf_post
    simp only [Prog.CoinFree, Prog.coinFreeB, Bool.and_eq_true] at *
    exact ⟨by assumption, by assumption⟩
  rw [mprog, Prog.law_seq, Prog.law_seq, law_coinsP (by decide) t _ (by simp [inputStore]),
    PMF.bind_map]
  simp only [Function.comp_def, Prog.law_eq_run_of_coinFree _ h.cf_setup, PMF.pure_bind,
    Prog.law_eq_run_of_coinFree _ hcp, PMF.map_bind]
  rw [PMF.bind_bind]
  simp only [PMF.pure_bind, PMF.pure_map]
  rw [← PMF.bind_pure_comp]
  congr 1

/-- The closed-form clock for the bounded loader with `n`, when the coins and the setup have at
most `A` primitives and the output at most `B`. -/
def clockB (n A B : ℕ) : ℕ :=
  (2 * (n + 1) + 2) + (A * (2 * (n + 1 + A) + 5) + 8000 * (n + 1 + A + 1) ^ 4 +
    B * (2 * (n + 1 + A + B) + 5)) + (2 * (n + 1 + A + B) + 2)

theorem time_machB_le {t : ℕ} {setup core post : Prog 42} {A B : ℕ}
    (h : Shape t setup core post A B) (n : ℕ) :
    (machB t setup core post n).time ≤ clockB n A B := by
  rw [machB, XProg.time_toMachineB, XProg.totalTimeB]
  have hb : ∀ i, Prog.inputBound (0 : Fin 42) (n + 1) i ≤ n + 1 := by
    intro i
    simp only [Prog.inputBound, Function.update_apply]
    split_ifs <;> omega
  obtain ⟨h1, h2⟩ := Kit.xubp_prog (ubp_global (mprog t setup core post) (n + 1)) _ hb
  have h3 := h2 1
  obtain ⟨h4, h5⟩ := timeBound_le_mprog h (n + 1)
  unfold clockB
  omega

/-- The clock is at most `8018 Y^4` once `n + A + B + 2 ≤ Y`. -/
theorem clockB_le {n A B Y : ℕ} (h : n + A + B + 2 ≤ Y) : clockB n A B ≤ 8018 * Y ^ 4 := by
  have hY : 1 ≤ Y := by omega
  have a1 : A * (2 * (n + 1 + A) + 5) ≤ Y * (7 * Y) := Nat.mul_le_mul (by omega) (by omega)
  have a2 : (n + 1 + A + 1) ^ 4 ≤ Y ^ 4 := Nat.pow_le_pow_left (by omega) 4
  have a3 : B * (2 * (n + 1 + A + B) + 5) ≤ Y * (7 * Y) := Nat.mul_le_mul (by omega) (by omega)
  have b1 : Y ≤ Y ^ 4 := Nat.le_self_pow (by norm_num) Y
  have b2 : Y * Y ≤ Y ^ 4 := by
    rw [show Y ^ 4 = (Y * Y) * (Y * Y) by ring]; exact Nat.le_mul_of_pos_right _ (by positivity)
  unfold clockB
  have : Y * (7 * Y) = 7 * (Y * Y) := by ring
  omega

theorem descLen_machB (t : ℕ) (setup core post : Prog 42) (n : ℕ) :
    (machB t setup core post n).descLen =
      6 * ((mprog t setup core post).size + (n + 3) + 2) * 3 ^ 42 * 3 ^ 0 *
        Machine.entryBits 42 ((mprog t setup core post).size + (n + 3) + 2) 0 := by
  rw [machB, XProg.descLen_toMachineB, XProg.card_state, XProg.size_prog]

/-- The description length is at most `1038 · 3^42 · Z²` once the states are at most `Z`. -/
theorem descLen_le {S Z : ℕ} (h : S ≤ Z) :
    6 * S * 3 ^ 42 * 3 ^ 0 * Machine.entryBits 42 S 0 ≤ 1038 * 3 ^ 42 * Z ^ 2 := by
  have hs : Nat.size S ≤ S := Nat.size_le.mpr Nat.lt_two_pow_self
  rcases Nat.eq_zero_or_pos Z with hZ | hZ
  · subst hZ; have : S = 0 := by omega
    subst this; simp
  have he : Machine.entryBits 42 S 0 ≤ 173 * Z := by
    unfold Machine.entryBits; simp only [Nat.size_zero]; omega
  calc 6 * S * 3 ^ 42 * 3 ^ 0 * Machine.entryBits 42 S 0
      ≤ 6 * Z * 3 ^ 42 * 1 * (173 * Z) := by gcongr; simp
    _ = 1038 * 3 ^ 42 * Z ^ 2 := by ring

theorem size_mprog_le {t : ℕ} {setup core post : Prog 42} {A B : ℕ}
    (h : Shape t setup core post A B) :
    (mprog t setup core post).size ≤ 60 * A + 60 * B + core.size := by
  have h1 := size_le_of_loopFree (p := coinsP (2 : Fin 42) 19 t ⨾ setup) ⟨lf_coinsP _ _ t, h.lf_setup⟩
  have h2 := size_le_of_loopFree h.lf_post
  have h3 : pcount (coinsP (2 : Fin 42) 19 t ⨾ setup) ≤ A := by
    simp only [pcount, pcount_coinsP]; exact h.pc_pre
  have h4 := h.pc_post
  have e : (mprog t setup core post).size =
      (coinsP (2 : Fin 42) 19 t ⨾ setup).size + (core.size + post.size) := rfl
  rw [e]
  omega

/-- Coin-free pieces give a deterministic machine (no coins drawn). -/
theorem deterministic_machB {setup core post : Prog 42} {A B : ℕ} (h : Shape 0 setup core post A B)
    (n : ℕ) : (machB 0 setup core post n).Deterministic := by
  refine XProg.deterministic_toMachineB _ ?_ 0 1 n
  have h1 := h.cf_setup
  have h2 := coinFree_of_noGrow h.ng_core
  have h3 := h.cf_post
  simp only [XProg.CoinFree, XProg.coinFreeB, Prog.CoinFree, mprog, Prog.coinFreeB, coinsP,
    Bool.and_eq_true, Bool.true_and] at *
  exact ⟨h1, h2, h3⟩

/-! ### Words -/

theorem val_append_replicate (u : List Bool) (m : ℕ) : val (u ++ List.replicate m false) = val u := by
  induction u with
  | nil =>
    induction m with
    | zero => rfl
    | succ m ih => simp only [List.nil_append, val_nil] at ih; simp [List.replicate_succ, ih]
  | cons b u ih => simp [ih]

/-- The value of a challenge is its value as a little-endian word. -/
theorem cval_eq_val : ∀ c : List Bool, Schnorr.cval c = val c
  | [] => rfl
  | b :: c => by rw [Schnorr.cval_cons, val_cons, cval_eq_val c]

/-- The scratch tapes `19 … 41` are blank. -/
def Blank19 (t : Store 42) : Prop := ∀ i : Fin 42, 19 ≤ i.val → t i = []

theorem Blank19.update {t : Store 42} (h : Blank19 t) {j : Fin 42} (hj : j.val < 19) (v : List Bool) :
    Blank19 (Function.update t j v) := fun i hi => by
  rw [Function.update_of_ne (by rintro rfl; omega)]; exact h i hi

theorem blank_input (x : List Bool) : Blank19 (inputStore (0 : Fin 42) x) := fun i hi => by
  rw [inputStore, Function.update_of_ne (by rintro rfl; simp at hi)]

/-! ### The arithmetic placed on the 42 tapes

Tapes: `0` input, `1` output, `2` coins `R`, `3` `q`, `4` the constant `1`, `5` `p`, `6` `g`,
`7` `q − 1`, `8` `q − 2`, `9` `p − 2`, `10 … 18` registers, `19 … 41` scratch. -/

/-- `10 := (1 · R) mod q`. -/
def uZ : Fin 20 → Fin 42 :=
  ![10, 4, 2, 3, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34]
/-- `11 := (1 · g^{[10]}) mod p`. -/
def uA1 : Fin 28 → Fin 42 :=
  ![11, 6, 10, 5, 4, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38,
    39, 40, 41]
/-- `13 := ([10] · [12]) mod q`. -/
def uM2 : Fin 20 → Fin 42 :=
  ![13, 10, 12, 3, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34]
/-- `14 := ([11] + [13]) mod q`. -/
def uS2 : Fin 13 → Fin 42 := ![14, 11, 13, 3, 19, 20, 21, 22, 23, 24, 25, 26, 27]
/-- `15 := [[11] < p]`. -/
def uLT : Fin 11 → Fin 42 := ![15, 19, 11, 5, 20, 21, 22, 23, 24, 25, 26]
/-- `16 := [[13] < q]`. -/
def uLZ : Fin 11 → Fin 42 := ![16, 19, 13, 3, 20, 21, 22, 23, 24, 25, 26]
/-- `17 := (1 · g^{[13]}) mod p`. -/
def uVA : Fin 28 → Fin 42 :=
  ![17, 6, 13, 5, 4, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38,
    39, 40, 41]
/-- `18 := ([11] · [10]^{[12]}) mod p`. -/
def uVB : Fin 28 → Fin 42 :=
  ![18, 10, 12, 5, 11, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38,
    39, 40, 41]
/-- `14 := ([7] · [13]) mod q`. -/
def uE1 : Fin 20 → Fin 42 :=
  ![14, 7, 13, 3, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34]
/-- `15 := ([12] + [14]) mod q`. -/
def uE2 : Fin 13 → Fin 42 := ![15, 12, 14, 3, 19, 20, 21, 22, 23, 24, 25, 26, 27]
/-- `16 := ([7] · [11]) mod q`. -/
def uE3 : Fin 20 → Fin 42 :=
  ![16, 7, 11, 3, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34]
/-- `14 := ([10] + [16]) mod q`. -/
def uE4 : Fin 13 → Fin 42 := ![14, 10, 16, 3, 19, 20, 21, 22, 23, 24, 25, 26, 27]
/-- `16 := (1 · [15]^{[8]}) mod q`. -/
def uE5 : Fin 28 → Fin 42 :=
  ![16, 15, 8, 3, 4, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38,
    39, 40, 41]
/-- `15 := ([14] · [16]) mod q`. -/
def uE6 : Fin 20 → Fin 42 :=
  ![15, 14, 16, 3, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34]
/-- `13 := (1 · g^{[10]}) mod p`. -/
def uS1 : Fin 28 → Fin 42 :=
  ![13, 6, 10, 5, 4, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38,
    39, 40, 41]
/-- `14 := (1 · [11]^{[12]}) mod p`. -/
def uSB : Fin 28 → Fin 42 :=
  ![14, 11, 12, 5, 4, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38,
    39, 40, 41]
/-- `15 := ([13] · [14]^{[9]}) mod p`. -/
def uST : Fin 28 → Fin 42 :=
  ![15, 14, 9, 5, 13, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38,
    39, 40, 41]

theorem uZ_inj : Function.Injective uZ := by decide
theorem uA1_inj : Function.Injective uA1 := by decide
theorem uM2_inj : Function.Injective uM2 := by decide
theorem uS2_inj : Function.Injective uS2 := by decide
theorem uLT_inj : Function.Injective uLT := by decide
theorem uLZ_inj : Function.Injective uLZ := by decide
theorem uVA_inj : Function.Injective uVA := by decide
theorem uVB_inj : Function.Injective uVB := by decide
theorem uE1_inj : Function.Injective uE1 := by decide
theorem uE2_inj : Function.Injective uE2 := by decide
theorem uE3_inj : Function.Injective uE3 := by decide
theorem uE4_inj : Function.Injective uE4 := by decide
theorem uE5_inj : Function.Injective uE5 := by decide
theorem uE6_inj : Function.Injective uE6 := by decide
theorem uS1_inj : Function.Injective uS1 := by decide
theorem uSB_inj : Function.Injective uSB := by decide
theorem uST_inj : Function.Injective uST := by decide

theorem uZ_sc : ∀ i : Fin 20, 4 ≤ i.val → 19 ≤ (uZ i).val := by decide
theorem uA1_sc : ∀ i : Fin 28, 5 ≤ i.val → 19 ≤ (uA1 i).val := by decide
theorem uM2_sc : ∀ i : Fin 20, 4 ≤ i.val → 19 ≤ (uM2 i).val := by decide
theorem uS2_sc : ∀ i : Fin 13, 4 ≤ i.val → 19 ≤ (uS2 i).val := by decide
theorem uLT_sc : ∀ i : Fin 11, 4 ≤ i.val → 19 ≤ (uLT i).val := by decide
theorem uLZ_sc : ∀ i : Fin 11, 4 ≤ i.val → 19 ≤ (uLZ i).val := by decide
theorem uVA_sc : ∀ i : Fin 28, 5 ≤ i.val → 19 ≤ (uVA i).val := by decide
theorem uVB_sc : ∀ i : Fin 28, 5 ≤ i.val → 19 ≤ (uVB i).val := by decide
theorem uE1_sc : ∀ i : Fin 20, 4 ≤ i.val → 19 ≤ (uE1 i).val := by decide
theorem uE2_sc : ∀ i : Fin 13, 4 ≤ i.val → 19 ≤ (uE2 i).val := by decide
theorem uE3_sc : ∀ i : Fin 20, 4 ≤ i.val → 19 ≤ (uE3 i).val := by decide
theorem uE4_sc : ∀ i : Fin 13, 4 ≤ i.val → 19 ≤ (uE4 i).val := by decide
theorem uE5_sc : ∀ i : Fin 28, 5 ≤ i.val → 19 ≤ (uE5 i).val := by decide
theorem uE6_sc : ∀ i : Fin 20, 4 ≤ i.val → 19 ≤ (uE6 i).val := by decide
theorem uS1_sc : ∀ i : Fin 28, 5 ≤ i.val → 19 ≤ (uS1 i).val := by decide
theorem uSB_sc : ∀ i : Fin 28, 5 ≤ i.val → 19 ≤ (uSB i).val := by decide
theorem uST_sc : ∀ i : Fin 28, 5 ≤ i.val → 19 ≤ (uST i).val := by decide

theorem noGrow_ltP : ltP.NoGrow := rfl
theorem wf_ltP : ltP.WF := wf_of_wfB (by decide)
theorem tbC_ltP : tbC ltP = 116 := rfl
theorem tbD_ltP : tbD ltP = 2 := rfl
theorem size_ltP : ltP.size = 1306 := rfl
theorem tbC_addModP : tbC ModArith.addModP = 349 := rfl
theorem tbD_addModP : tbD ModArith.addModP = 2 := rfl

/-- `ltP` placed on the tapes `u`. -/
theorem run_map_ltP {u : Fin 11 → Fin 42} (hu : Function.Injective u)
    (hsc : ∀ i : Fin 11, 4 ≤ i.val → 19 ≤ (u i).val) (h1 : 19 ≤ (u 1).val) (s : Store 42)
    (hB : Blank19 s) (hl : (s (u 2)).length = (s (u 3)).length) (h0 : s (u 2) ≠ []) :
    run (map u ltP) s = Function.update s (u 0) [decide (val (s (u 2)) < val (s (u 3)))] :=
  run_map_eq_update hu _ s 0 _ (run_ltP (s ∘ u) ⟨hB _ h1, fun i hi => hB _ (hsc i hi)⟩ hl h0)

/-- A relabelled program leaves the tapes outside its range alone. -/
theorem run_map_other {n : ℕ} {u : Fin n → Fin 42} (hu : Function.Injective u) (q : Prog n)
    (s : Store 42) {j : Fin 42} (hj : ∀ m, u m ≠ j) : run (map u q) s j = s j := by
  rw [run_map hu]; exact extend_apply_of_not_mem _ _ hj

/-! ### Schnorr's machines -/

namespace SchnorrImpl

open NumberKit

variable (P : DLog.ZpParams) (p : SigmaProtocol.Params) (t : ℕ)

/-- The width of an exponent word `sc P a`: `⌊log₂ q⌋ + 1`. -/
def Sw : ℕ := Nat.log2 P.q + 1
/-- The word of `q − 1`. -/
def QM1w : List Bool := toBits (DHImpl.W P) (P.q - 1)
/-- The word of `q − 2`. -/
def QM2w : List Bool := toBits (DHImpl.W P) (P.q - 2)
/-- The word of `p − 2`. -/
def PM2w : List Bool := toBits (DHImpl.W P) (P.p - 2)
/-- Zero padding from `m` bits to `W` bits. -/
def pad (m : ℕ) : List Bool := List.replicate (DHImpl.W P - m) false
/-- The parameters word `(1^λ, 1^ℓ, desc)`. -/
def pw : List Bool := SigmaProtocol.paramsWord (Schnorr.rel P) p
/-- The length of the frame of the parameters word. -/
def Fpw : ℕ := (MultiTapeTM.frame (pw P p)).length

/-- Write the constants `q, 1, p, g mod p, q − 1, q − 2, p − 2` on tapes `3 … 9`. -/
def setupC : Prog 42 :=
  emitW 3 (DHImpl.Qw P) ⨾ emitW 4 (DHImpl.ONEw P) ⨾ emitW 5 (DHImpl.Mw P) ⨾ emitW 6 (DHImpl.Gw P) ⨾
    emitW 7 (QM1w P) ⨾ emitW 8 (QM2w P) ⨾ emitW 9 (PM2w P)

/-- The constants are on tapes `3 … 9`. -/
structure Consts (s : Store 42) : Prop where
  h3 : s 3 = DHImpl.Qw P
  h4 : s 4 = DHImpl.ONEw P
  h5 : s 5 = DHImpl.Mw P
  h6 : s 6 = DHImpl.Gw P
  h7 : s 7 = QM1w P
  h8 : s 8 = QM2w P
  h9 : s 9 = PM2w P

variable {P}

theorem Consts.update {s : Store 42} (h : Consts P s) {j : Fin 42} (hj : 9 < j.val ∨ j.val < 3)
    (v : List Bool) : Consts P (Function.update s j v) := by
  have n3 : (3 : Fin 42) ≠ j := by rintro rfl; simp at hj
  have n4 : (4 : Fin 42) ≠ j := by rintro rfl; simp at hj
  have n5 : (5 : Fin 42) ≠ j := by rintro rfl; simp at hj
  have n6 : (6 : Fin 42) ≠ j := by rintro rfl; simp at hj
  have n7 : (7 : Fin 42) ≠ j := by rintro rfl; simp at hj
  have n8 : (8 : Fin 42) ≠ j := by rintro rfl; simp at hj
  have n9 : (9 : Fin 42) ≠ j := by rintro rfl; simp at hj
  exact ⟨by rw [Function.update_of_ne n3, h.h3], by rw [Function.update_of_ne n4, h.h4],
    by rw [Function.update_of_ne n5, h.h5], by rw [Function.update_of_ne n6, h.h6],
    by rw [Function.update_of_ne n7, h.h7], by rw [Function.update_of_ne n8, h.h8],
    by rw [Function.update_of_ne n9, h.h9]⟩

/-- **The setup of the constants**: tapes `3 … 9` get the constants, the others are unchanged. -/
theorem run_setupC (s : Store 42) (h : ∀ j : Fin 42, 3 ≤ j.val → j.val ≤ 9 → s j = []) :
    Consts P (run (setupC P) s) ∧ ∀ j : Fin 42, (j.val < 3 ∨ 9 < j.val) → run (setupC P) s j = s j := by
  simp only [setupC, run_seq, run_emitW]
  have h3 := h 3 (by decide) (by decide)
  have h4 := h 4 (by decide) (by decide)
  have h5 := h 5 (by decide) (by decide)
  have h6 := h 6 (by decide) (by decide)
  have h7 := h 7 (by decide) (by decide)
  have h8 := h 8 (by decide) (by decide)
  have h9 := h 9 (by decide) (by decide)
  refine ⟨⟨by simp [h3], by simp [h4], by simp [h5], by simp [h6], by simp [h7], by simp [h8],
    by simp [h9]⟩, fun j hj => ?_⟩
  have n3 : j ≠ 3 := by rintro rfl; simp at hj
  have n4 : j ≠ 4 := by rintro rfl; simp at hj
  have n5 : j ≠ 5 := by rintro rfl; simp at hj
  have n6 : j ≠ 6 := by rintro rfl; simp at hj
  have n7 : j ≠ 7 := by rintro rfl; simp at hj
  have n8 : j ≠ 8 := by rintro rfl; simp at hj
  have n9 : j ≠ 9 := by rintro rfl; simp at hj
  simp [Function.update_of_ne, n3, n4, n5, n6, n7, n8, n9]

theorem W_pos : DHImpl.W P ≠ 0 := by simp [DHImpl.W]

theorem lt_two_pow_Sw {a : ℕ} (ha : a < P.q) : a < 2 ^ Sw P :=
  lt_trans ha Nat.lt_log2_self

/-- Modular exponentiation placed with modulus tape `m ∈ {3, 5}`. -/
theorem run_pow {u : Fin 28 → Fin 42} (hu : Function.Injective u)
    (hsc : ∀ i : Fin 28, 5 ≤ i.val → 19 ≤ (u i).val) (s : Store 42) (hB : Blank19 s)
    (M : ℕ) (hM : val (s (u 3)) = M) (hMl : (s (u 3)).length = DHImpl.W P) (hMW : 2 * M ≤ 2 ^ DHImpl.W P)
    (hb : (s (u 1)).length = DHImpl.W P) (hc : (s (u 4)).length = DHImpl.W P)
    (hbv : val (s (u 1)) < M) (hcv : val (s (u 4)) < M) :
    run (map u ModArith.powModP) s =
      Function.update s (u 0) (toBits (DHImpl.W P) (val (s (u 4)) * val (s (u 1)) ^ val (s (u 2)) % M)) := by
  rw [ModArith.run_map_powModP hu s (fun i hi => hB _ (hsc i hi)) (by rw [hMl, hb])
    (by rw [hMl, hc]) (DHImpl.ne_nil_W hMl) (by rw [hM]; exact hbv) (by rw [hM]; exact hcv)
    (by rw [hM, hMl]; exact hMW), ModArith.powModW, hM, hMl]

section Facts

variable (hv : P.Valid)
include hv

theorem q_lt_W : P.q < 2 ^ DHImpl.W P := lt_trans (DHImpl.valid_facts hv).2.2.1 (DHImpl.p_lt_W hv)

theorem two_q_le : 2 * P.q ≤ 2 ^ DHImpl.W P := by
  have := (DHImpl.valid_facts hv).2.2.1
  have := DHImpl.two_p_le hv
  omega

theorem val_QM1w : val (QM1w P) = P.q - 1 := ModArith.toBits_lt_val (by have := q_lt_W hv; omega)
theorem val_QM2w : val (QM2w P) = P.q - 2 := ModArith.toBits_lt_val (by have := q_lt_W hv; omega)
theorem val_PM2w : val (PM2w P) = P.p - 2 :=
  ModArith.toBits_lt_val (by have := DHImpl.p_lt_W hv; omega)

theorem Sw_le : Sw P ≤ P.width := by
  have h := (DHImpl.valid_facts hv).2.2.1
  simp only [Sw, DLog.ZpParams.width]
  have := Nat.log_mono_right (b := 2) h.le
  rw [← Nat.log2_eq_log_two, ← Nat.log2_eq_log_two] at this
  omega

theorem Sw_lt_W : Sw P < DHImpl.W P := by have := Sw_le hv; simp [DHImpl.W]; omega

/-- `q` modular multiplication placed with modulus tape `3`. -/
theorem run_mulq {u : Fin 20 → Fin 42} (hu : Function.Injective u)
    (hsc : ∀ i : Fin 20, 4 ≤ i.val → 19 ≤ (u i).val) (h3 : u 3 = 3) (s : Store 42)
    (hB : Blank19 s) (hC : Consts P s) (hl : (s (u 1)).length = DHImpl.W P) (hx : val (s (u 1)) < P.q) :
    run (map u ModArith.mulModP) s =
      Function.update s (u 0) (toBits (DHImpl.W P) (val (s (u 1)) * val (s (u 2)) % P.q)) := by
  rw [ModArith.run_map_mulModP hu s (fun i hi => hB _ (hsc i hi)) (by rw [h3, hC.h3]; simpa using hl)
    (by rw [h3, hC.h3]; exact DHImpl.ne_nil_W (DHImpl.len_Qw (P := P)))
    (by rw [h3, hC.h3, DHImpl.val_Qw hv]; exact hx)
    (by rw [h3, hC.h3, DHImpl.val_Qw hv, DHImpl.len_Qw]; exact two_q_le hv),
    ModArith.mulModW, h3, hC.h3, DHImpl.val_Qw hv, DHImpl.len_Qw]

/-- `q` modular addition placed with modulus tape `3`. -/
theorem run_addq {u : Fin 13 → Fin 42} (hu : Function.Injective u)
    (hsc : ∀ i : Fin 13, 4 ≤ i.val → 19 ≤ (u i).val) (h3 : u 3 = 3) (s : Store 42)
    (hB : Blank19 s) (hC : Consts P s) (ha : (s (u 1)).length = DHImpl.W P) (hb : (s (u 2)).length = DHImpl.W P)
    (hav : val (s (u 1)) < P.q) (hbv : val (s (u 2)) < P.q) :
    run (map u ModArith.addModP) s =
      Function.update s (u 0) (toBits (DHImpl.W P) ((val (s (u 1)) + val (s (u 2))) % P.q)) := by
  rw [ModArith.run_map_addModP hu s (fun i hi => hB _ (hsc i hi)) (by rw [h3, hC.h3]; simpa using ha)
    (by rw [h3, hC.h3]; simpa using hb)
    (by rw [h3, hC.h3]; exact DHImpl.ne_nil_W (DHImpl.len_Qw (P := P)))
    (by rw [h3, hC.h3, DHImpl.val_Qw hv]; exact hav) (by rw [h3, hC.h3, DHImpl.val_Qw hv]; exact hbv)
    (by rw [h3, hC.h3, DHImpl.val_Qw hv, DHImpl.len_Qw]; exact two_q_le hv),
    ModArith.addModW, h3, hC.h3, DHImpl.val_Qw hv, DHImpl.len_Qw]

end Facts

/-! #### `P₁`: draw `α_t`, output `(g^{α_t}, α_t)` -/

variable (P)

/-- `10 := R mod q`, `11 := g^{[10]} mod p`. -/
def coreP1 : Prog 42 := map uZ ModArith.mulModP ⨾ map uA1 ModArith.powModP
/-- Output `(g^{α_t}, α_t)`. -/
def postP1 : Prog 42 := outG 1 11 P.width ⨾ outG 1 10 (Sw P)

variable {P}

theorem run_coreP1 (hv : P.Valid) (s : Store 42) (hB : Blank19 s) (hC : Consts P s) :
    run (coreP1) s = Function.update (Function.update s 10 (toBits (DHImpl.W P) (val (s 2) % P.q))) 11
      (toBits (DHImpl.W P) (P.g ^ (val (s 2) % P.q) % P.p)) := by
  have hf := DHImpl.valid_facts hv
  rw [coreP1, run_seq, run_mulq hv uZ_inj uZ_sc rfl s hB hC (by rw [show uZ 1 = 4 from rfl, hC.h4]; simp)
    (by rw [show uZ 1 = 4 from rfl, hC.h4, DHImpl.val_ONEw hv]; omega)]
  simp only [show uZ 0 = 10 from rfl, show uZ 1 = 4 from rfl, show uZ 2 = 2 from rfl, hC.h4,
    DHImpl.val_ONEw hv, one_mul]
  set s1 := Function.update s 10 (toBits (DHImpl.W P) (val (s 2) % P.q)) with hs1
  have hC1 : Consts P s1 := hC.update (by decide) _
  have e10 : s1 10 = toBits (DHImpl.W P) (val (s 2) % P.q) := by simp [hs1]
  rw [run_pow uA1_inj uA1_sc s1 (hB.update (by decide) _) P.p
    (by rw [show uA1 3 = 5 from rfl, hC1.h5, DHImpl.val_Mw hv])
    (by rw [show uA1 3 = 5 from rfl, hC1.h5]; simp) (DHImpl.two_p_le hv)
    (by rw [show uA1 1 = 6 from rfl, hC1.h6]; simp) (by rw [show uA1 4 = 4 from rfl, hC1.h4]; simp)
    (by rw [show uA1 1 = 6 from rfl, hC1.h6, DHImpl.val_Gw hv]; exact Nat.mod_lt _ (by omega))
    (by rw [show uA1 4 = 4 from rfl, hC1.h4, DHImpl.val_ONEw hv]; omega)]
  simp only [show uA1 0 = 11 from rfl, show uA1 1 = 6 from rfl, show uA1 2 = 10 from rfl,
    show uA1 4 = 4 from rfl, hC1.h4, hC1.h6, e10, DHImpl.val_ONEw hv, DHImpl.val_Gw hv,
    DHImpl.val_E hv, one_mul, ← Nat.pow_mod]

/-! #### Encodings -/

theorem grp_eq (v : ℕ) : Schnorr.grp P v = toBits P.width v := by
  rw [Schnorr.grp, bitsLE_eq_toBits]

theorem sc_eq (a : ℕ) : Schnorr.sc P a = toBits (Sw P) a := by
  rw [Schnorr.sc, DLog.GroupDesc.encScalar, bitsLE_eq_toBits]; rfl

theorem val_gen_pow (a : ℕ) : (Schnorr.gen P ^ a).val = P.g ^ a % P.p := by
  rw [Schnorr.gen, ← Nat.cast_pow, ZMod.val_natCast]

theorem take_Sw (hv : P.Valid) (v : ℕ) : (toBits (DHImpl.W P) v).take (Sw P) = toBits (Sw P) v :=
  ModArith.take_toBits _ _ _ (Sw_lt_W hv).le

theorem length_grp (v : ℕ) : (Schnorr.grp P v).length = P.width := by simp [grp_eq]
theorem length_sc (a : ℕ) : (Schnorr.sc P a).length = Sw P := by simp [sc_eq]

variable (P) in
/-- The state of a machine after the setup of the constants: the constants on `3 … 9`, the input
`x` on `0`, the coins `u` on `2`, every other tape blank. -/
structure Init (s : Store 42) (x u : List Bool) : Prop where
  consts : Consts P s
  t0 : s 0 = x
  t1 : s 1 = []
  t2 : s 2 = u
  blank : ∀ j : Fin 42, 10 ≤ j.val → s j = []

theorem Init.blank19 {s : Store 42} {x u : List Bool} (h : Init P s x u) : Blank19 s :=
  fun j hj => h.blank j (by omega)

variable (P) in
theorem init_setupC (x u : List Bool) :
    Init P (run (setupC P) (Function.update (inputStore 0 x) 2 u)) x u := by
  obtain ⟨hC, hO⟩ := run_setupC (P := P) (Function.update (inputStore 0 x) 2 u) (fun j h1 h2 => by
    rw [Function.update_of_ne (by rintro rfl; simp at h1), inputStore,
      Function.update_of_ne (by rintro rfl; simp at h1)])
  refine ⟨hC, ?_, ?_, ?_, fun j hj => ?_⟩
  · rw [hO 0 (by decide)]; simp [inputStore]
  · rw [hO 1 (by decide)]; simp [inputStore]
  · rw [hO 2 (by decide)]; simp
  · rw [hO j (Or.inr (by omega)), Function.update_of_ne (by rintro rfl; simp at hj), inputStore,
      Function.update_of_ne (by rintro rfl; simp at hj)]

/-- **The output of `P₁`** after the coins `u`: `(g^α_t, α_t)` with `α_t = val u mod q`. -/
theorem out_P1 (hv : P.Valid) (x u : List Bool) :
    run (postP1 P) (run coreP1 (run (setupC P) (Function.update (inputStore 0 x) 2 u))) 1 =
      encodeTuple [Schnorr.grp P (Schnorr.gen P ^ (val u % P.q)).val,
        Schnorr.sc P (val u % P.q)] := by
  have hI := init_setupC P x u
  rw [run_coreP1 hv _ hI.blank19 hI.consts, hI.t2]
  set s := run (setupC P) (Function.update (inputStore 0 x) 2 u)
  rw [postP1, run_seq, run_outG (a := 11) (by decide) _ _ (by simp [DHImpl.W])]
  rw [run_outG (a := 10) (by decide) _ _ (by have := Sw_lt_W hv; simp; omega)]
  simp [hI.t1, DHImpl.take_W, take_Sw hv, grp_eq, sc_eq, val_gen_pow, Prog.encodeTuple_cons,
    Prog.encodeTuple_nil]

/-! #### Parsing the input -/

theorem run_skip (s : Store 42) (v r : List Bool) (h : s 0 = MultiTapeTM.frame v ++ r) (n : ℕ)
    (hn : n = (MultiTapeTM.frame v).length) : run (dropN 0 n) s = Function.update s 0 r := by
  rw [NumberKit.run_dropN, h, hn, List.drop_left]

theorem run_skipW (s : Store 42) (v r : List Bool) (h : s 0 = MultiTapeTM.frame v ++ r) (m : ℕ)
    (hm : v.length = m) : run (dropN 0 (2 * m + 1)) s = Function.update s 0 r :=
  run_skip s v r h _ (by rw [Prog.length_frame, hm])

theorem run_skip2 (s : Store 42) (v₁ v₂ r : List Bool)
    (h : s 0 = MultiTapeTM.frame v₁ ++ (MultiTapeTM.frame v₂ ++ r)) (m : ℕ) (h₁ : v₁.length = m)
    (h₂ : v₂.length = m) : run (dropN 0 (4 * m + 2)) s = Function.update s 0 r := by
  rw [NumberKit.run_dropN, h, ← List.append_assoc, List.drop_left']
  simp [Prog.length_frame, h₁, h₂]; ring

/-- Read the frame of `v` from tape `0` onto tape `o`, then append the padding `pd`. -/
def rd (o : Fin 42) (m : ℕ) (pd : List Bool) : Prog 42 := unframeN o 0 m ⨾ emitW o pd

theorem run_rd {o : Fin 42} (ho : o ≠ 0) (s : Store 42) (v r pd : List Bool)
    (h : s 0 = MultiTapeTM.frame v ++ r) (m : ℕ) (hm : v.length = m) :
    run (rd o m pd) s = Function.update (Function.update s 0 r) o (s o ++ v ++ pd) := by
  subst hm
  rw [rd, run_seq, run_unframeN ho v r s h, NumberKit.run_emitW]
  funext i
  by_cases hi : i = o
  · subst hi; simp [ho]
  · by_cases h0 : i = 0
    · subst h0; simp [Ne.symm ho]
    · simp [hi, h0]

theorem lf_rd (o : Fin 42) (m : ℕ) (pd : List Bool) : (rd o m pd).LoopFree :=
  ⟨lf_unframeN _ _ _, lf_emitW _ _⟩
theorem cf_rd (o : Fin 42) (m : ℕ) (pd : List Bool) : (rd o m pd).CoinFree := by
  have h1 := cf_unframeN o 0 m
  have h2 := coinFree_emitW o pd
  simp only [rd, Prog.CoinFree, Prog.coinFreeB, Bool.and_eq_true] at *
  exact ⟨h1, h2⟩
theorem wf_rd (o : Fin 42) (m : ℕ) (pd : List Bool) : (rd o m pd).WF :=
  ⟨wf_unframeN _ _ _, wf_emitW _ _⟩
theorem pcount_rd (o : Fin 42) (m : ℕ) (pd : List Bool) :
    pcount (rd o m pd) = 3 * m + pd.length + 2 := by
  simp only [rd, pcount, pcount_unframeN, pcount_emitW]; ring

theorem lf_dropN' (n : ℕ) : (dropN (0 : Fin 42) n).LoopFree := lf_dropN _ _

theorem frame_append (v : List Bool) (rest : List (List Bool)) :
    encodeTuple (v :: rest) = MultiTapeTM.frame v ++ encodeTuple rest := Prog.encodeTuple_cons _ _

theorem length_pad_app {v : List Bool} {m : ℕ} (hv : v.length = m) (hm : m ≤ DHImpl.W P) :
    (v ++ pad P m).length = DHImpl.W P := by simp [pad, hv]; omega

theorem val_pad_app (v : List Bool) (m : ℕ) : val (v ++ pad P m) = val v := val_append_replicate _ _

theorem val_sc (hv : P.Valid) {a : ℕ} (ha : a < P.q) : val (Schnorr.sc P a) = a := by
  rw [sc_eq, ModArith.toBits_lt_val (lt_two_pow_Sw ha)]

theorem val_grp {b : ℕ} (hb : b < 2 ^ P.width) : val (Schnorr.grp P b) = b := by
  rw [grp_eq, ModArith.toBits_lt_val hb]

/-! #### `P₂`: `α_z = α_t + α c mod q` -/

variable (P)

/-- The constants; `10 := α ++ 0…`, skip `y`, `11 := α_t ++ 0…`, `12 := c`. -/
def setupP2 : Prog 42 :=
  setupC P ⨾ dropN 0 (Fpw P p) ⨾ rd 10 (Sw P) (pad P (Sw P)) ⨾ dropN 0 (2 * P.width + 1) ⨾
    rd 11 (Sw P) (pad P (Sw P)) ⨾ rd 12 p.chalLen []
/-- `13 := [10] · [12] mod q`, `14 := [11] + [13] mod q`. -/
def coreP2 : Prog 42 := map uM2 ModArith.mulModP ⨾ map uS2 ModArith.addModP
/-- Output `α_z`. -/
def postP2 : Prog 42 := outG 1 14 (Sw P)

variable {P}

theorem out_core_P2 (hv : P.Valid) (s : Store 42) (hB : Blank19 s) (hC : Consts P s)
    (hx : (s 10).length = DHImpl.W P) (hxv : val (s 10) < P.q)
    (ha : (s 11).length = DHImpl.W P) (hav : val (s 11) < P.q) :
    run (postP2 P) (run coreP2 s) 1 =
      s 1 ++ MultiTapeTM.frame (toBits (Sw P) ((val (s 11) + val (s 10) * val (s 12)) % P.q)) := by
  have hq := (DHImpl.valid_facts hv).2.1
  rw [coreP2, run_seq, run_mulq hv uM2_inj uM2_sc rfl s hB hC hx hxv]
  simp only [show uM2 0 = 13 from rfl, show uM2 1 = 10 from rfl, show uM2 2 = 12 from rfl]
  set s1 := Function.update s 13 (toBits (DHImpl.W P) (val (s 10) * val (s 12) % P.q)) with hs1
  have v13 : val (s1 13) = val (s 10) * val (s 12) % P.q := by
    rw [hs1, Function.update_self, ModArith.toBits_lt_val (lt_trans (Nat.mod_lt _ (by omega))
      (q_lt_W hv))]
  rw [run_addq hv uS2_inj uS2_sc rfl s1 (hB.update (by decide) _) (hC.update (by decide) _)
    (by simp [show uS2 1 = 11 from rfl, hs1, ha]) (by simp [show uS2 2 = 13 from rfl, hs1])
    (by simp [show uS2 1 = 11 from rfl, hs1, hav])
    (by rw [show uS2 2 = 13 from rfl, v13]; exact Nat.mod_lt _ (by omega))]
  simp only [show uS2 0 = 14 from rfl, show uS2 1 = 11 from rfl, show uS2 2 = 13 from rfl, v13]
  rw [postP2, run_outG (by decide) _ _ (by have := Sw_lt_W hv; simp; omega)]
  simp [hs1, take_Sw hv, Nat.add_mod_mod]

theorem setup_P2 (X Y A C u : List Bool) (hY : Y.length = P.width) (hX : X.length = Sw P)
    (hA : A.length = Sw P) (hc : C.length = p.chalLen) :
    let s := run (setupP2 P p) (Function.update (inputStore 0
      (encodeTuple [pw P p, X, Y, A, C])) 2 u)
    Blank19 s ∧ Consts P s ∧ s 1 = [] ∧ s 10 = X ++ pad P (Sw P) ∧ s 11 = A ++ pad P (Sw P) ∧
      s 12 = C := by
  intro s
  simp only [s, setupP2, run_seq]
  have hI := init_setupC P (encodeTuple [pw P p, X, Y, A, C]) u
  set s1 := run (setupC P) (Function.update (inputStore 0 (encodeTuple [pw P p, X, Y, A, C])) 2 u)
  have b10 := hI.blank 10 (by decide)
  have b11 := hI.blank 11 (by decide)
  have b12 := hI.blank 12 (by decide)
  rw [run_skip s1 (pw P p) _ (by rw [hI.t0, frame_append]) (Fpw P p) rfl]
  rw [run_rd (o := 10) (by decide) _ X (encodeTuple [Y, A, C]) _ (by simp [frame_append]) _ hX]
  rw [run_skipW _ Y (encodeTuple [A, C]) (by simp [frame_append]) P.width hY]
  rw [run_rd (o := 11) (by decide) _ A (encodeTuple [C]) _ (by simp [frame_append]) _ hA]
  rw [run_rd (o := 12) (by decide) _ C [] _ (by simp [frame_append, Prog.encodeTuple_nil]) _ hc]
  have hB := hI.blank19
  have hC := hI.consts
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ((((((hB.update (by decide) _).update (by decide) _).update (by decide) _).update
      (by decide) _).update (by decide) _).update (by decide) _).update (by decide) _ |>.update
      (by decide) _
  · exact ((((((((hC.update (by decide) _).update (by decide) _).update (by decide) _).update
      (by decide) _).update (by decide) _).update (by decide) _).update (by decide) _).update
      (by decide) _)
  · simp [hI.t1]
  · simp [b10]
  · simp [b11]
  · simp [b12]

/-! #### `V`: check `g^{α_z} = u_t · u^c` -/

theorem take_app_ge {l₁ l₂ : List Bool} {i : ℕ} (h : l₁.length ≤ i) :
    (l₁ ++ l₂).take i = l₁ ++ l₂.take (i - l₁.length) := by
  rw [List.take_append, List.take_of_length_le h]

theorem unframeN_other {o x j : Fin 42} (hjo : j ≠ o) (hjx : j ≠ x) : ∀ (m : ℕ) (s : Store 42),
    run (unframeN o x m) s j = s j
  | 0, s => by simp [unframeN, run_prim, Prim.apply, hjx]
  | m + 1, s => by
    simp only [unframeN, run_seq, run_prim, Prim.apply]
    rw [unframeN_other hjo hjx m]
    simp [hjo, hjx]

theorem rd_other {o j : Fin 42} (hjo : j ≠ o) (hj0 : j ≠ 0) (m : ℕ) (pd : List Bool) (s : Store 42) :
    run (rd o m pd) s j = s j := by
  rw [rd, run_seq, NumberKit.run_emitW, Function.update_of_ne hjo, unframeN_other hjo hj0]

variable (P)

/-- A bound on the input lengths of all five algorithms. -/
def nIn : ℕ := Fpw P p + 8 * P.width + 4 * p.chalLen + 8

/-- The constants, skip the parameters, `10 := y ++ 0`. -/
def preV : Prog 42 := setupC P ⨾ dropN 0 (Fpw P p) ⨾ rd 10 P.width [false]
/-- After the checked `t`: `11 ++= 0`, `12 := c`. -/
def midV : Prog 42 := emitW 11 [false] ⨾ rd 12 p.chalLen []
/-- The checked part of the verifier's setup. -/
def restV : Prog 42 :=
  chkN 11 0 14 P.width ⨾ midV p ⨾ chkN 13 0 14 (Sw P) ⨾ emitW 13 (pad P (Sw P))
/-- The verifier's setup: `10 := y`, `11 := t` (checked: exactly `w` bits, else flag `14`),
`12 := c`, `13 := z` (checked: exactly `⌊log₂ q⌋ + 1` bits, else flag `14`), padded. -/
def setupV : Prog 42 := preV P p ⨾ restV P p
/-- `15 := [[11] < p]`, `16 := [[13] < q]`, `17 := g^{[13]} mod p`, `18 := [11] · [10]^{[12]} mod p`. -/
def coreV : Prog 42 :=
  map uLT ltP ⨾ map uLZ ltP ⨾ map uVA ModArith.powModP ⨾ map uVB ModArith.powModP

/-- Output `[b]`. -/
def emitB (b : Bool) : Prog 42 := emitW 1 (MultiTapeTM.frame [b])
/-- `2 := [[17] = [18]]`; accept iff the flag `14` is blank and `15`, `16`, `2` hold. -/
def postV : Prog 42 :=
  .prim (.eq 17 18 2) ⨾ .ifBlank 14 (.ifBit 15 (.ifBit 16 (.ifBit 2 (emitB true) (emitB false))
    (emitB false)) (emitB false)) (emitB false)

variable {P}

theorem run_postV (s : Store 42) :
    run postV s 1 = s 1 ++ MultiTapeTM.frame
      [decide (s 14 = [] ∧ hd (s 15) = true ∧ hd (s 16) = true ∧ s 17 = s 18)] := by
  simp only [postV, emitB, run_seq, run_prim, Prim.apply, run_ifBlank, run_ifBit, NumberKit.run_emitW]
  have e14 : Function.update s 2 [decide (s 17 = s 18)] 14 = s 14 := by simp
  have e15 : Function.update s 2 [decide (s 17 = s 18)] 15 = s 15 := by simp
  have e16 : Function.update s 2 [decide (s 17 = s 18)] 16 = s 16 := by simp
  have e1 : Function.update s 2 [decide (s 17 = s 18)] 1 = s 1 := by simp
  rw [e14, e15, e16]
  split_ifs with h1 h2 h3 h4 <;> simp_all

/-- **The core of `V`** on registers `10 = y`, `11 = t`, `12 = c`, `13 = z` (as `W`-bit words). -/
theorem run_coreV (hv : P.Valid) (s : Store 42) (hB : Blank19 s) (hC : Consts P s)
    (hy : (s 10).length = DHImpl.W P) (hyv : val (s 10) < P.p)
    (ht : (s 11).length = DHImpl.W P) (hz : (s 13).length = DHImpl.W P) :
    run coreV s 1 = s 1 ∧ run coreV s 14 = s 14 ∧
      run coreV s 15 = [decide (val (s 11) < P.p)] ∧ run coreV s 16 = [decide (val (s 13) < P.q)] ∧
      run coreV s 17 = toBits (DHImpl.W P) (P.g ^ val (s 13) % P.p) ∧
      (val (s 11) < P.p →
        run coreV s 18 = toBits (DHImpl.W P) (val (s 11) * val (s 10) ^ val (s 12) % P.p)) := by
  have hf := DHImpl.valid_facts hv
  have hW := W_pos (P := P)
  have hne11 : s 11 ≠ [] := fun h0 => hW (by rw [← ht, h0]; rfl)
  have hne13 : s 13 ≠ [] := fun h0 => hW (by rw [← hz, h0]; rfl)
  simp only [coreV, run_seq]
  rw [run_map_ltP uLT_inj uLT_sc (by decide) s hB (by simp [show uLT 2 = 11 from rfl,
    show uLT 3 = 5 from rfl, hC.h5, ht]) (by rw [show uLT 2 = 11 from rfl]; exact hne11)]
  simp only [show uLT 0 = 15 from rfl, show uLT 2 = 11 from rfl, show uLT 3 = 5 from rfl, hC.h5,
    DHImpl.val_Mw hv]
  set s1 := Function.update s 15 [decide (val (s 11) < P.p)] with hs1
  rw [run_map_ltP uLZ_inj uLZ_sc (by decide) s1 (hB.update (by decide) _)
    (by simp [show uLZ 2 = 13 from rfl, show uLZ 3 = 3 from rfl, hs1, hC.h3, hz])
    (by rw [show uLZ 2 = 13 from rfl]; simpa [hs1] using hne13)]
  simp only [show uLZ 0 = 16 from rfl, show uLZ 2 = 13 from rfl, show uLZ 3 = 3 from rfl]
  have f13 : s1 13 = s 13 := by simp [hs1]
  have f3 : s1 3 = DHImpl.Qw P := by simp [hs1, hC.h3]
  rw [f13, f3, DHImpl.val_Qw hv]
  set s2 := Function.update s1 16 [decide (val (s 13) < P.q)] with hs2
  have hB2 : Blank19 s2 := (hB.update (by decide) _).update (by decide) _
  have hC2 : Consts P s2 := (hC.update (by decide) _).update (by decide) _
  rw [run_pow uVA_inj uVA_sc s2 hB2 P.p (by rw [show uVA 3 = 5 from rfl, hC2.h5, DHImpl.val_Mw hv])
    (by rw [show uVA 3 = 5 from rfl, hC2.h5]; simp) (DHImpl.two_p_le hv)
    (by rw [show uVA 1 = 6 from rfl, hC2.h6]; simp) (by rw [show uVA 4 = 4 from rfl, hC2.h4]; simp)
    (by rw [show uVA 1 = 6 from rfl, hC2.h6, DHImpl.val_Gw hv]; exact Nat.mod_lt _ (by omega))
    (by rw [show uVA 4 = 4 from rfl, hC2.h4, DHImpl.val_ONEw hv]; omega)]
  simp only [show uVA 0 = 17 from rfl, show uVA 1 = 6 from rfl, show uVA 2 = 13 from rfl,
    show uVA 4 = 4 from rfl, hC2.h4, hC2.h6, DHImpl.val_ONEw hv, DHImpl.val_Gw hv, one_mul,
    ← Nat.pow_mod]
  have g13 : s2 13 = s 13 := by simp [hs2, hs1]
  rw [g13]
  set s3 := Function.update s2 17 (toBits (DHImpl.W P) (P.g ^ val (s 13) % P.p)) with hs3
  have o14 : ∀ m, uVB m ≠ 14 := by decide
  have o15 : ∀ m, uVB m ≠ 15 := by decide
  have o16 : ∀ m, uVB m ≠ 16 := by decide
  have o17 : ∀ m, uVB m ≠ 17 := by decide
  have o1 : ∀ m, uVB m ≠ 1 := by decide
  refine ⟨by rw [run_map_other uVB_inj _ _ o1]; simp [hs3, hs2, hs1],
    by rw [run_map_other uVB_inj _ _ o14]; simp [hs3, hs2, hs1],
    by rw [run_map_other uVB_inj _ _ o15]; simp [hs3, hs2, hs1],
    by rw [run_map_other uVB_inj _ _ o16]; simp [hs3, hs2],
    by rw [run_map_other uVB_inj _ _ o17]; simp [hs3], fun htv => ?_⟩
  have h3_5 : s3 5 = DHImpl.Mw P := by simp [hs3, hs2, hs1, hC.h5]
  have h3_10 : s3 10 = s 10 := by simp [hs3, hs2, hs1]
  have h3_11 : s3 11 = s 11 := by simp [hs3, hs2, hs1]
  have h3_12 : s3 12 = s 12 := by simp [hs3, hs2, hs1]
  rw [run_pow uVB_inj uVB_sc s3 (hB2.update (by decide) _) P.p
    (by rw [show uVB 3 = 5 from rfl, h3_5, DHImpl.val_Mw hv])
    (by rw [show uVB 3 = 5 from rfl, h3_5]; simp) (DHImpl.two_p_le hv)
    (by rw [show uVB 1 = 10 from rfl, h3_10, hy]) (by rw [show uVB 4 = 11 from rfl, h3_11, ht])
    (by rw [show uVB 1 = 10 from rfl, h3_10]; exact hyv)
    (by rw [show uVB 4 = 11 from rfl, h3_11]; exact htv)]
  simp [show uVB 0 = 18 from rfl, show uVB 1 = 10 from rfl, show uVB 2 = 12 from rfl,
    show uVB 4 = 11 from rfl, h3_10, h3_11, h3_12]

theorem pre_V (Y R u : List Bool) (hY : Y.length = P.width) :
    let s := run (preV P p) (Function.update (inputStore 0
      (MultiTapeTM.frame (pw P p) ++ (MultiTapeTM.frame Y ++ R))) 2 u)
    s 0 = R ∧ s 1 = [] ∧ s 2 = u ∧ s 10 = Y ++ [false] ∧ s 11 = [] ∧ s 12 = [] ∧ s 13 = [] ∧
      s 14 = [] ∧ Blank19 s ∧ Consts P s := by
  intro s
  simp only [s, preV, run_seq]
  have hI := init_setupC P (MultiTapeTM.frame (pw P p) ++ (MultiTapeTM.frame Y ++ R)) u
  set s1 := run (setupC P) (Function.update (inputStore 0
    (MultiTapeTM.frame (pw P p) ++ (MultiTapeTM.frame Y ++ R))) 2 u)
  rw [run_skip s1 (pw P p) _ hI.t0 (Fpw P p) rfl]
  rw [run_rd (o := 10) (by decide) _ Y R _ (by simp) _ hY]
  have b := hI.blank
  refine ⟨by simp, by simp [hI.t1], by simp [hI.t2], by simp [b 10 (by decide)],
    by simp [b 11 (by decide)], by simp [b 12 (by decide)], by simp [b 13 (by decide)],
    by simp [b 14 (by decide)],
    (((hI.blank19.update (j := 0) (by decide) _).update (j := 0) (by decide) _).update (j := 10)
      (by decide) _),
    (((hI.consts.update (j := 0) (by decide) _).update (j := 0) (by decide) _).update (j := 10)
      (by decide) _)⟩

theorem rest_V_good (s : Store 42) (T C Z r : List Bool) (hT : T.length = P.width)
    (hC : C.length = p.chalLen) (hZ : Z.length = Sw P)
    (hs0 : s 0 = MultiTapeTM.frame T ++ (MultiTapeTM.frame C ++ (MultiTapeTM.frame Z ++ r)))
    (h11 : s 11 = []) (h12 : s 12 = []) (h13 : s 13 = []) :
    let s' := run (restV P p) s
    s' 11 = T ++ [false] ∧ s' 12 = C ∧ s' 13 = Z ++ pad P (Sw P) ∧
      ∀ j : Fin 42, j ≠ 0 → j ≠ 11 → j ≠ 12 → j ≠ 13 → s' j = s j := by
  intro s'
  simp only [s', restV, midV, run_seq]
  rw [← hT, run_chkN (by decide) T _ s hs0, NumberKit.run_emitW 11]
  rw [run_rd (o := 12) (by decide) _ C (MultiTapeTM.frame Z ++ r) _ (by simp) _ hC]
  rw [← hZ, run_chkN (o := 13) (f := 14) (by decide) Z r, NumberKit.run_emitW 13]
  · refine ⟨by simp [h11], by simp [h12], by simp [h13], fun j h0 h11 h12 h13 => ?_⟩
    simp [h0, h11, h12, h13]
  · simp

theorem flag_V (s : Store 42) (h14 : s 14 = []) (t c z : List Bool) (hc : c.length = p.chalLen)
    (K : ℕ) (hK : 2 * P.width + 2 * p.chalLen + 2 ≤ K)
    (hs0 : s 0 = (MultiTapeTM.frame t ++ (MultiTapeTM.frame c ++ (MultiTapeTM.frame z ++ []))).take K)
    (h : run (restV P p) s 14 = []) : t.length = P.width ∧ z.length = Sw P := by
  simp only [restV, midV, run_seq] at h
  rw [NumberKit.run_emitW, Function.update_of_ne (by decide)] at h
  set s1 := run (chkN 11 0 14 P.width) s with hs1
  obtain ⟨e, he⟩ := chkN_flag (o := (13 : Fin 42)) (x := 0) (f := 14) (by decide) (by decide) (Sw P)
    (run (rd 12 p.chalLen []) (run (emitW 11 [false]) s1))
  have hZf := h
  rw [he, List.append_eq_nil_iff] at h
  have hm : s1 14 = [] := by
    rw [← h.1, rd_other (by decide) (by decide), NumberKit.run_emitW, Function.update_of_ne (by decide)]
  obtain ⟨u, r, hu, hur⟩ := frame_of_chkN (o := (11 : Fin 42)) (x := 0) (f := 14) (by decide)
    (by decide) (by decide) P.width s h14 hm
  have htu : u = t := frame_take_inj u t r _ K (by rw [← hur, hs0])
  subst htu
  refine ⟨hu, ?_⟩
  have hK1 : (MultiTapeTM.frame u).length ≤ K := by rw [Prog.length_frame]; omega
  rw [take_app_ge hK1] at hs0
  rw [hs1, ← hu, run_chkN (by decide) u _ s hs0, NumberKit.run_emitW] at hZf
  have hK2 : (MultiTapeTM.frame c).length ≤ K - (MultiTapeTM.frame u).length := by
    rw [Prog.length_frame, Prog.length_frame]; omega
  rw [take_app_ge hK2, run_rd (o := 12) (by decide) _ c
    ((MultiTapeTM.frame z ++ []).take
      (K - (MultiTapeTM.frame u).length - (MultiTapeTM.frame c).length)) _ (by simp) _ hc] at hZf
  obtain ⟨u', r', hu', hur'⟩ := frame_of_chkN' (o := (13 : Fin 42)) (x := 0) (f := 14) (by decide)
    (by decide) (by decide) (Sw P) _ hZf (by simp [h14])
  rw [Function.update_of_ne (by decide), Function.update_self] at hur'
  have := frame_take_inj u' z r' [] _ hur'.symm
  rw [← this, hu']

theorem restV_one (s : Store 42) : run (restV P p) s 1 = s 1 := by
  simp only [restV, midV, run_seq]
  rw [NumberKit.run_emitW, Function.update_of_ne (by decide),
    chkN_other (by decide) (by decide) (by decide), rd_other (by decide) (by decide),
    NumberKit.run_emitW, Function.update_of_ne (by decide),
    chkN_other (by decide) (by decide) (by decide)]

theorem coreV_other (s : Store 42) (j : Fin 42) (hj : j = 1 ∨ j = 14) : run coreV s j = s j := by
  simp only [coreV, run_seq]
  rcases hj with rfl | rfl <;>
  rw [run_map_other uVB_inj _ _ (by decide), run_map_other uVA_inj _ _ (by decide),
    run_map_other uLZ_inj _ _ (by decide), run_map_other uLT_inj _ _ (by decide)]

theorem acc_len {u : ℕ} {t c z : List Bool} (h : Schnorr.Acc P u t c z) :
    t.length = P.width ∧ z.length = Sw P := by
  obtain ⟨a, b, -, -, rfl, rfl, -⟩ := h
  exact ⟨length_grp b, length_sc a⟩

theorem toBits_inj {W a b : ℕ} (ha : a < 2 ^ W) (hb : b < 2 ^ W) :
    toBits W a = toBits W b ↔ a = b := by
  constructor
  · intro h
    have := congrArg val h
    rwa [ModArith.toBits_lt_val ha, ModArith.toBits_lt_val hb] at this
  · rintro rfl; rfl

theorem stmt_lt (y : (Schnorr.rel P).Y) (hv : P.Valid) : y.val < P.p := by
  obtain ⟨α, hα⟩ := y.2.2
  rw [hα]; exact Nat.mod_lt _ (by have := (DHImpl.valid_facts hv).1; omega)

/-- `Acc` with the words decoded, when the lengths are right. -/
theorem acc_iff (hv : P.Valid) (y : (Schnorr.rel P).Y) (t c z : List Bool)
    (ht : t.length = P.width) (hz : z.length = Sw P) :
    Schnorr.Acc P y.val t c z ↔ val z < P.q ∧ val t < P.p ∧
      P.g ^ val z % P.p = val t * y.val ^ val c % P.p := by
  have hpos := (DHImpl.valid_facts hv).1
  constructor
  · rintro ⟨a, b, ha, hb, rfl, rfl, he⟩
    rw [val_sc hv ha, val_grp (lt_trans hb (DHImpl.valid_facts hv).2.2.2)]
    refine ⟨ha, hb, ?_⟩
    rw [← ZMod.natCast_eq_natCast_iff', Nat.cast_pow, Nat.cast_mul, Nat.cast_pow, ← cval_eq_val c]
    exact he
  · rintro ⟨ha, hb, he⟩
    refine ⟨val z, val t, ha, hb, ?_, ?_, ?_⟩
    · rw [sc_eq, ← hz, toBits_val]
    · rw [grp_eq, ← ht, toBits_val]
    · rw [← ZMod.natCast_eq_natCast_iff', Nat.cast_pow, Nat.cast_mul, Nat.cast_pow,
        ← cval_eq_val c] at he
      exact he

open Classical in
/-- **The output of `V`** on every `(t, z)` (and a challenge `c ∈ {0,1}^ℓ`): `[1]` exactly on the
accepting conversations. -/
theorem out_V (hv : P.Valid) (y : (Schnorr.rel P).Y) (t c z : List Bool) (hc : c.length = p.chalLen) :
    run postV (run coreV (run (setupV P p) (Function.update (inputStore 0
      ((encodeTuple [pw P p, Schnorr.grp P y.val, t, c, z]).take (nIn P p + 1))) 2 []))) 1 =
      MultiTapeTM.frame [decide (Schnorr.Acc P y.val t c z)] := by
  have hf := DHImpl.valid_facts hv
  have hSw := Sw_le hv
  set Y := Schnorr.grp P y.val with hYd
  have hY : Y.length = P.width := length_grp _
  set R := encodeTuple [t, c, z] with hRd
  have hx : encodeTuple [pw P p, Y, t, c, z] =
      MultiTapeTM.frame (pw P p) ++ (MultiTapeTM.frame Y ++ R) := by
    simp [hRd, frame_append]
  have h1 : (MultiTapeTM.frame (pw P p)).length ≤ nIn P p + 1 := by
    rw [nIn, Fpw]; omega
  have h2 : (MultiTapeTM.frame Y).length ≤ nIn P p + 1 - (MultiTapeTM.frame (pw P p)).length := by
    rw [Prog.length_frame, hY, nIn, Fpw]; omega
  rw [hx, take_app_ge h1, take_app_ge h2]
  set K := nIn P p + 1 - (MultiTapeTM.frame (pw P p)).length - (MultiTapeTM.frame Y).length with hK
  have hKv : K = 6 * P.width + 4 * p.chalLen + 8 := by
    rw [hK, nIn, Fpw, Prog.length_frame, Prog.length_frame, hY]; omega
  obtain ⟨p0, p1, -, p10, p11, p12, p13, p14, pB, pC⟩ := pre_V p Y (R.take K) [] hY
  simp only [setupV, run_seq]
  set s0 := run (preV P p) (Function.update (inputStore 0
    (MultiTapeTM.frame (pw P p) ++ (MultiTapeTM.frame Y ++ R.take K))) 2 []) with hs0
  set s := run (restV P p) s0 with hs
  rw [run_postV, coreV_other s 1 (Or.inl rfl), hs, restV_one, p1, List.nil_append, ← hs]
  congr 3
  apply propext
  by_cases hl : t.length = P.width ∧ z.length = Sw P
  · have hRl : R.length ≤ K := by
      simp [hRd, Prog.encodeTuple_cons, Prog.encodeTuple_nil, Prog.length_frame, hl.1, hl.2, hc,
        hKv]
      omega
    rw [List.take_of_length_le hRl] at p0
    obtain ⟨g11, g12, g13, gO⟩ := rest_V_good p s0 t c z [] hl.1 hc hl.2
      (by rw [p0, hRd]; simp [frame_append, Prog.encodeTuple_nil]) p11 p12 p13
    rw [← hs] at g11 g12 g13 gO
    have s10 : s 10 = Y ++ [false] := by rw [gO 10 (by decide) (by decide) (by decide) (by decide), p10]
    have s14 : s 14 = [] := by rw [gO 14 (by decide) (by decide) (by decide) (by decide), p14]
    have hB : Blank19 s := fun j hj => by
      rw [gO j (by rintro rfl; simp at hj) (by rintro rfl; simp at hj) (by rintro rfl; simp at hj)
        (by rintro rfl; simp at hj)]; exact pB j hj
    have hC : Consts P s := ⟨by rw [gO 3 (by decide) (by decide) (by decide) (by decide), pC.h3],
      by rw [gO 4 (by decide) (by decide) (by decide) (by decide), pC.h4],
      by rw [gO 5 (by decide) (by decide) (by decide) (by decide), pC.h5],
      by rw [gO 6 (by decide) (by decide) (by decide) (by decide), pC.h6],
      by rw [gO 7 (by decide) (by decide) (by decide) (by decide), pC.h7],
      by rw [gO 8 (by decide) (by decide) (by decide) (by decide), pC.h8],
      by rw [gO 9 (by decide) (by decide) (by decide) (by decide), pC.h9]⟩
    have vY : val (s 10) = y.val := by
      rw [s10, val_append_false, hYd, val_grp y.2.1]
    have vT : val (s 11) = val t := by rw [g11, val_append_false]
    have vZ : val (s 13) = val z := by rw [g13, val_pad_app]
    have yp := stmt_lt y hv
    obtain ⟨c1, c14, c15, c16, c17, c18⟩ := run_coreV hv s hB hC
      (by rw [s10]; simp [hY, DHImpl.W]) (by rw [vY]; exact yp)
      (by rw [g11]; simp [hl.1, DHImpl.W]) (by rw [g13]; exact length_pad_app hl.2 (Sw_lt_W hv).le)
    rw [c14, c15, c16, c17, s14, acc_iff hv y t c z hl.1 hl.2, vT, vZ]
    by_cases hb : val t < P.p
    · rw [c18 (by rw [vT]; exact hb), vT, vY, g12,
        toBits_inj (lt_trans (Nat.mod_lt _ (by omega)) (DHImpl.p_lt_W hv))
          (lt_trans (Nat.mod_lt _ (by omega)) (DHImpl.p_lt_W hv))]
      simp [hb]
    · simp [hb]
  · have h14 : s 14 ≠ [] := by
      intro h0
      exact hl (flag_V p s0 p14 t c z hc K (by rw [hKv]; omega)
        (by rw [p0, hRd]; simp [frame_append, Prog.encodeTuple_nil]) h0)
    rw [coreV_other s 14 (Or.inr rfl)]
    constructor
    · rintro ⟨h0, -⟩; exact absurd h0 h14
    · intro h; exact absurd (acc_len h) hl

/-! #### `Ext`: `Δα / Δc` in `Z_q`, the inverse by Fermat (`x^{q−2}`) -/

variable (P)

/-- Skip `y`, `t`; `12 := c ++ 0…`, `10 := α_z ++ 0…`, `13 := c'`, `11 := α_z'`. -/
def setupE : Prog 42 :=
  setupC P ⨾ dropN 0 (Fpw P p) ⨾ dropN 0 (4 * P.width + 2) ⨾
    rd 12 p.chalLen (pad P p.chalLen) ⨾ rd 10 (Sw P) (pad P (Sw P)) ⨾ rd 13 p.chalLen [] ⨾
    rd 11 (Sw P) []
/-- `14 := (q−1)c'`, `15 := c + [14]` (`= Δc`), `16 := (q−1)α_z'`, `14 := α_z + [16]` (`= Δα`),
`16 := [15]^{q−2}` (`= Δc⁻¹`), `15 := [14] · [16]`, all mod `q`. -/
def coreE : Prog 42 :=
  map uE1 ModArith.mulModP ⨾ map uE2 ModArith.addModP ⨾ map uE3 ModArith.mulModP ⨾
    map uE4 ModArith.addModP ⨾ map uE5 ModArith.powModP ⨾ map uE6 ModArith.mulModP
/-- Output the witness. -/
def postE : Prog 42 := outG 1 15 (Sw P)

variable {P}

theorem setup_E (Y T C Z C' Z' u : List Bool) (hY : Y.length = P.width) (hT : T.length = P.width)
    (hC : C.length = p.chalLen) (hZ : Z.length = Sw P) (hC' : C'.length = p.chalLen)
    (hZ' : Z'.length = Sw P) :
    let s := run (setupE P p) (Function.update (inputStore 0
      (encodeTuple [pw P p, Y, T, C, Z, C', Z'])) 2 u)
    Blank19 s ∧ Consts P s ∧ s 1 = [] ∧ s 10 = Z ++ pad P (Sw P) ∧ s 11 = Z' ∧
      s 12 = C ++ pad P p.chalLen ∧ s 13 = C' := by
  intro s
  simp only [s, setupE, run_seq]
  have hI := init_setupC P (encodeTuple [pw P p, Y, T, C, Z, C', Z']) u
  set s1 := run (setupC P) (Function.update (inputStore 0 (encodeTuple [pw P p, Y, T, C, Z, C', Z'])) 2 u)
  have b10 := hI.blank 10 (by decide)
  have b11 := hI.blank 11 (by decide)
  have b12 := hI.blank 12 (by decide)
  have b13 := hI.blank 13 (by decide)
  rw [run_skip s1 (pw P p) _ (by rw [hI.t0, frame_append]) (Fpw P p) rfl]
  rw [run_skip2 _ Y T (encodeTuple [C, Z, C', Z']) (by simp [frame_append]) P.width hY hT]
  rw [run_rd (o := 12) (by decide) _ C (encodeTuple [Z, C', Z']) _ (by simp [frame_append]) _ hC]
  rw [run_rd (o := 10) (by decide) _ Z (encodeTuple [C', Z']) _ (by simp [frame_append]) _ hZ]
  rw [run_rd (o := 13) (by decide) _ C' (encodeTuple [Z']) _ (by simp [frame_append]) _ hC']
  rw [run_rd (o := 11) (by decide) _ Z' [] _ (by simp [frame_append, Prog.encodeTuple_nil]) _ hZ']
  have hB := hI.blank19
  have hCs := hI.consts
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    have : j ≠ 0 := by rintro rfl; simp at hj
    have : j ≠ 10 := by rintro rfl; simp at hj
    have : j ≠ 11 := by rintro rfl; simp at hj
    have : j ≠ 12 := by rintro rfl; simp at hj
    have : j ≠ 13 := by rintro rfl; simp at hj
    simp [*, hB j hj]
  · constructor <;> simp [hCs.h3, hCs.h4, hCs.h5, hCs.h6, hCs.h7, hCs.h8, hCs.h9]
  · simp [hI.t1]
  · simp [b10]
  · simp [b11]
  · simp [b12]
  · simp [b13]

theorem out_core_E (hv : P.Valid) (s : Store 42) (hB : Blank19 s) (hC : Consts P s)
    (hz : (s 10).length = DHImpl.W P) (hzv : val (s 10) < P.q)
    (hc : (s 12).length = DHImpl.W P) (hcv : val (s 12) < P.q) :
    run (postE P) (run coreE s) 1 = s 1 ++ MultiTapeTM.frame (toBits (Sw P)
      ((val (s 10) + (P.q - 1) * val (s 11) % P.q) % P.q *
        ((val (s 12) + (P.q - 1) * val (s 13) % P.q) % P.q) ^ (P.q - 2) % P.q % P.q)) := by
  have hq := (DHImpl.valid_facts hv).2.1
  have hqW := q_lt_W hv
  have vm : ∀ n, val (toBits (DHImpl.W P) (n % P.q)) = n % P.q := fun n =>
    ModArith.toBits_lt_val (lt_trans (Nat.mod_lt _ (by omega)) hqW)
  have lW : ∀ n, (toBits (DHImpl.W P) n).length = DHImpl.W P := fun n => length_toBits _ _
  have q1 : val (QM1w P) = P.q - 1 := val_QM1w hv
  simp only [coreE, run_seq]
  -- 14 := (q-1) c'
  rw [run_mulq hv uE1_inj uE1_sc rfl s hB hC (by rw [show uE1 1 = 7 from rfl, hC.h7, QM1w, lW])
    (by rw [show uE1 1 = 7 from rfl, hC.h7, q1]; omega)]
  simp only [show uE1 0 = 14 from rfl, show uE1 1 = 7 from rfl, show uE1 2 = 13 from rfl, hC.h7, q1]
  set s1 := Function.update s 14 (toBits (DHImpl.W P) ((P.q - 1) * val (s 13) % P.q)) with hs1
  have hB1 : Blank19 s1 := hB.update (by decide) _
  have hC1 : Consts P s1 := hC.update (by decide) _
  -- 15 := c + [14]
  rw [run_addq hv uE2_inj uE2_sc rfl s1 hB1 hC1 (by simp [show uE2 1 = 12 from rfl, hs1, hc])
    (by simp [show uE2 2 = 14 from rfl, hs1, lW]) (by simp [show uE2 1 = 12 from rfl, hs1, hcv])
    (by rw [show uE2 2 = 14 from rfl, hs1, Function.update_self, vm]; exact Nat.mod_lt _ (by omega))]
  simp only [show uE2 0 = 15 from rfl, show uE2 1 = 12 from rfl, show uE2 2 = 14 from rfl]
  have e12 : s1 12 = s 12 := by simp [hs1]
  have e14 : s1 14 = toBits (DHImpl.W P) ((P.q - 1) * val (s 13) % P.q) := by simp [hs1]
  rw [e12, e14, vm]
  set D := (val (s 12) + (P.q - 1) * val (s 13) % P.q) % P.q with hD
  set s2 := Function.update s1 15 (toBits (DHImpl.W P) D) with hs2
  have hB2 : Blank19 s2 := hB1.update (by decide) _
  have hC2 : Consts P s2 := hC1.update (by decide) _
  -- 16 := (q-1) z'
  rw [run_mulq hv uE3_inj uE3_sc rfl s2 hB2 hC2 (by rw [show uE3 1 = 7 from rfl, hC2.h7, QM1w, lW])
    (by rw [show uE3 1 = 7 from rfl, hC2.h7, q1]; omega)]
  simp only [show uE3 0 = 16 from rfl, show uE3 1 = 7 from rfl, show uE3 2 = 11 from rfl, hC2.h7, q1]
  have e11 : s2 11 = s 11 := by simp [hs2, hs1]
  rw [e11]
  set s3 := Function.update s2 16 (toBits (DHImpl.W P) ((P.q - 1) * val (s 11) % P.q)) with hs3
  have hB3 : Blank19 s3 := hB2.update (by decide) _
  have hC3 : Consts P s3 := hC2.update (by decide) _
  -- 14 := z + [16]
  rw [run_addq hv uE4_inj uE4_sc rfl s3 hB3 hC3 (by simp [show uE4 1 = 10 from rfl, hs3, hs2, hs1, hz])
    (by simp [show uE4 2 = 16 from rfl, hs3, lW]) (by simp [show uE4 1 = 10 from rfl, hs3, hs2, hs1, hzv])
    (by rw [show uE4 2 = 16 from rfl, hs3, Function.update_self, vm]; exact Nat.mod_lt _ (by omega))]
  simp only [show uE4 0 = 14 from rfl, show uE4 1 = 10 from rfl, show uE4 2 = 16 from rfl]
  have e10 : s3 10 = s 10 := by simp [hs3, hs2, hs1]
  have e16 : s3 16 = toBits (DHImpl.W P) ((P.q - 1) * val (s 11) % P.q) := by simp [hs3]
  rw [e10, e16, vm]
  set A := (val (s 10) + (P.q - 1) * val (s 11) % P.q) % P.q with hA
  set s4 := Function.update s3 14 (toBits (DHImpl.W P) A) with hs4
  have hB4 : Blank19 s4 := hB3.update (by decide) _
  have hC4 : Consts P s4 := hC3.update (by decide) _
  have f15 : s4 15 = toBits (DHImpl.W P) D := by simp [hs4, hs3, hs2]
  -- 16 := [15]^(q-2)
  rw [run_pow uE5_inj uE5_sc s4 hB4 P.q (by rw [show uE5 3 = 3 from rfl, hC4.h3, DHImpl.val_Qw hv])
    (by rw [show uE5 3 = 3 from rfl, hC4.h3]; simp) (two_q_le hv)
    (by rw [show uE5 1 = 15 from rfl, f15, lW]) (by rw [show uE5 4 = 4 from rfl, hC4.h4]; simp)
    (by rw [show uE5 1 = 15 from rfl, f15, hD, vm]; exact Nat.mod_lt _ (by omega))
    (by rw [show uE5 4 = 4 from rfl, hC4.h4, DHImpl.val_ONEw hv]; omega)]
  simp only [show uE5 0 = 16 from rfl, show uE5 1 = 15 from rfl, show uE5 2 = 8 from rfl,
    show uE5 4 = 4 from rfl, hC4.h4, hC4.h8, f15, DHImpl.val_ONEw hv, val_QM2w hv, one_mul]
  rw [hD, vm, ← hD]
  set s5 := Function.update s4 16 (toBits (DHImpl.W P) (D ^ (P.q - 2) % P.q)) with hs5
  have f14 : s5 14 = toBits (DHImpl.W P) A := by simp [hs5, hs4]
  -- 15 := [14] · [16]
  rw [run_mulq hv uE6_inj uE6_sc rfl s5 (hB4.update (by decide) _) (hC4.update (by decide) _)
    (by rw [show uE6 1 = 14 from rfl, f14, lW])
    (by rw [show uE6 1 = 14 from rfl, f14, hA, vm]; exact Nat.mod_lt _ (by omega))]
  simp only [show uE6 0 = 15 from rfl, show uE6 1 = 14 from rfl, show uE6 2 = 16 from rfl, f14]
  rw [hA, vm, ← hA, show s5 16 = toBits (DHImpl.W P) (D ^ (P.q - 2) % P.q) by simp [hs5], vm]
  rw [postE, run_outG (by decide) _ _ (by have := Sw_lt_W hv; simp; omega)]
  simp [hs5, hs4, hs3, hs2, hs1, take_Sw hv]

/-! #### `Sim`: `α_z ← R mod q`, `u_t = g^{α_z} · (u^c)^{p−2}` (Fermat) -/

variable (P)

/-- `11 := y ++ 0`, `12 := c`. -/
def setupS : Prog 42 :=
  setupC P ⨾ dropN 0 (Fpw P p) ⨾ rd 11 P.width [false] ⨾ rd 12 p.chalLen []
/-- `10 := R mod q`, `13 := g^{[10]}`, `14 := [11]^{[12]}`, `15 := [13] · [14]^{p−2}`, mod `p`. -/
def coreS : Prog 42 :=
  map uZ ModArith.mulModP ⨾ map uS1 ModArith.powModP ⨾ map uSB ModArith.powModP ⨾
    map uST ModArith.powModP
/-- Output `(u_t, α_z)`. -/
def postS : Prog 42 := outG 1 15 P.width ⨾ outG 1 10 (Sw P)

variable {P}

theorem setup_S (Y C u : List Bool) (hY : Y.length = P.width) (hC : C.length = p.chalLen) :
    let s := run (setupS P p) (Function.update (inputStore 0 (encodeTuple [pw P p, Y, C])) 2 u)
    Blank19 s ∧ Consts P s ∧ s 1 = [] ∧ s 2 = u ∧ s 11 = Y ++ [false] ∧ s 12 = C := by
  intro s
  simp only [s, setupS, run_seq]
  have hI := init_setupC P (encodeTuple [pw P p, Y, C]) u
  set s1 := run (setupC P) (Function.update (inputStore 0 (encodeTuple [pw P p, Y, C])) 2 u)
  have b11 := hI.blank 11 (by decide)
  have b12 := hI.blank 12 (by decide)
  rw [run_skip s1 (pw P p) _ (by rw [hI.t0, frame_append]) (Fpw P p) rfl]
  rw [run_rd (o := 11) (by decide) _ Y (encodeTuple [C]) _ (by simp [frame_append]) _ hY]
  rw [run_rd (o := 12) (by decide) _ C [] _ (by simp [frame_append, Prog.encodeTuple_nil]) _ hC]
  have hB := hI.blank19
  have hCs := hI.consts
  refine ⟨?_, ?_, by simp [hI.t1], by simp [hI.t2], by simp [b11], by simp [b12]⟩
  · intro j hj
    have : j ≠ 0 := by rintro rfl; simp at hj
    have : j ≠ 11 := by rintro rfl; simp at hj
    have : j ≠ 12 := by rintro rfl; simp at hj
    simp [*, hB j hj]
  · constructor <;> simp [hCs.h3, hCs.h4, hCs.h5, hCs.h6, hCs.h7, hCs.h8, hCs.h9]

theorem out_core_S (hv : P.Valid) (s : Store 42) (hB : Blank19 s) (hC : Consts P s)
    (hy : (s 11).length = DHImpl.W P) (hyv : val (s 11) < P.p) :
    run (postS P) (run coreS s) 1 = s 1 ++ MultiTapeTM.frame (toBits P.width
      (P.g ^ (val (s 2) % P.q) % P.p * (val (s 11) ^ val (s 12) % P.p) ^ (P.p - 2) % P.p)) ++
        MultiTapeTM.frame (toBits (Sw P) (val (s 2) % P.q)) := by
  have hf := DHImpl.valid_facts hv
  have hpW := DHImpl.p_lt_W hv
  have vm : ∀ n, val (toBits (DHImpl.W P) (n % P.p)) = n % P.p := fun n =>
    ModArith.toBits_lt_val (lt_trans (Nat.mod_lt _ (by omega)) hpW)
  have lW : ∀ n, (toBits (DHImpl.W P) n).length = DHImpl.W P := fun n => length_toBits _ _
  simp only [coreS, run_seq]
  rw [run_mulq hv uZ_inj uZ_sc rfl s hB hC (by rw [show uZ 1 = 4 from rfl, hC.h4]; simp)
    (by rw [show uZ 1 = 4 from rfl, hC.h4, DHImpl.val_ONEw hv]; omega)]
  simp only [show uZ 0 = 10 from rfl, show uZ 1 = 4 from rfl, show uZ 2 = 2 from rfl, hC.h4,
    DHImpl.val_ONEw hv, one_mul]
  set s1 := Function.update s 10 (toBits (DHImpl.W P) (val (s 2) % P.q)) with hs1
  have hB1 : Blank19 s1 := hB.update (by decide) _
  have hC1 : Consts P s1 := hC.update (by decide) _
  have e10 : s1 10 = toBits (DHImpl.W P) (val (s 2) % P.q) := by simp [hs1]
  rw [run_pow uS1_inj uS1_sc s1 hB1 P.p (by rw [show uS1 3 = 5 from rfl, hC1.h5, DHImpl.val_Mw hv])
    (by rw [show uS1 3 = 5 from rfl, hC1.h5]; simp) (DHImpl.two_p_le hv)
    (by rw [show uS1 1 = 6 from rfl, hC1.h6]; simp) (by rw [show uS1 4 = 4 from rfl, hC1.h4]; simp)
    (by rw [show uS1 1 = 6 from rfl, hC1.h6, DHImpl.val_Gw hv]; exact Nat.mod_lt _ (by omega))
    (by rw [show uS1 4 = 4 from rfl, hC1.h4, DHImpl.val_ONEw hv]; omega)]
  simp only [show uS1 0 = 13 from rfl, show uS1 1 = 6 from rfl, show uS1 2 = 10 from rfl,
    show uS1 4 = 4 from rfl, hC1.h4, hC1.h6, e10, DHImpl.val_ONEw hv, DHImpl.val_Gw hv,
    DHImpl.val_E hv, one_mul, ← Nat.pow_mod]
  set G := P.g ^ (val (s 2) % P.q) % P.p with hG
  set s2 := Function.update s1 13 (toBits (DHImpl.W P) G) with hs2
  have hB2 : Blank19 s2 := hB1.update (by decide) _
  have hC2 : Consts P s2 := hC1.update (by decide) _
  have e11 : s2 11 = s 11 := by simp [hs2, hs1]
  have e12 : s2 12 = s 12 := by simp [hs2, hs1]
  rw [run_pow uSB_inj uSB_sc s2 hB2 P.p (by rw [show uSB 3 = 5 from rfl, hC2.h5, DHImpl.val_Mw hv])
    (by rw [show uSB 3 = 5 from rfl, hC2.h5]; simp) (DHImpl.two_p_le hv)
    (by rw [show uSB 1 = 11 from rfl, e11, hy]) (by rw [show uSB 4 = 4 from rfl, hC2.h4]; simp)
    (by rw [show uSB 1 = 11 from rfl, e11]; exact hyv)
    (by rw [show uSB 4 = 4 from rfl, hC2.h4, DHImpl.val_ONEw hv]; omega)]
  simp only [show uSB 0 = 14 from rfl, show uSB 1 = 11 from rfl, show uSB 2 = 12 from rfl,
    show uSB 4 = 4 from rfl, hC2.h4, e11, e12, DHImpl.val_ONEw hv, one_mul]
  set B := val (s 11) ^ val (s 12) % P.p with hBd
  set s3 := Function.update s2 14 (toBits (DHImpl.W P) B) with hs3
  have hC3 : Consts P s3 := hC2.update (by decide) _
  have f13 : s3 13 = toBits (DHImpl.W P) G := by simp [hs3, hs2]
  have f14 : s3 14 = toBits (DHImpl.W P) B := by simp [hs3]
  have vG : val (toBits (DHImpl.W P) G) = G := by rw [hG, vm]
  have vB : val (toBits (DHImpl.W P) B) = B := by rw [hBd, vm]
  rw [run_pow uST_inj uST_sc s3 ((hB2.update (by decide) _)) P.p
    (by rw [show uST 3 = 5 from rfl, hC3.h5, DHImpl.val_Mw hv])
    (by rw [show uST 3 = 5 from rfl, hC3.h5]; simp)
    (DHImpl.two_p_le hv) (by rw [show uST 1 = 14 from rfl, f14, lW])
    (by rw [show uST 4 = 13 from rfl, f13, lW])
    (by rw [show uST 1 = 14 from rfl, f14, vB, hBd]; exact Nat.mod_lt _ (by omega))
    (by rw [show uST 4 = 13 from rfl, f13, vG, hG]; exact Nat.mod_lt _ (by omega))]
  simp only [show uST 0 = 15 from rfl, show uST 1 = 14 from rfl, show uST 2 = 9 from rfl,
    show uST 4 = 13 from rfl, f13, f14, vG, vB,
    hC3.h9, val_PM2w hv]
  rw [postS, run_seq, run_outG (a := 15) (by decide) _ _ (by simp [DHImpl.W])]
  rw [run_outG (a := 10) (by decide) _ _ (by have := Sw_lt_W hv; simp [hs3, hs2, hs1]; omega)]
  simp [hs3, hs2, hs1, DHImpl.take_W, take_Sw hv, hC.h9, val_PM2w hv]

/-! #### Arithmetic: Fermat inverses -/

theorem fermat_inv {n : ℕ} [hn : Fact n.Prime] {x : ZMod n} (hx : x ≠ 0) : x ^ (n - 2) = x⁻¹ := by
  have h1 := ZMod.pow_card_sub_one_eq_one hx
  have h2 := hn.out.two_le
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← pow_succ, show n - 2 + 1 = n - 1 by omega, h1]

theorem cast_qm1 (q : ℕ) (hq : 1 ≤ q) : ((q - 1 : ℕ) : ZMod q) = -1 := by
  rw [Nat.cast_sub hq, ZMod.natCast_self, Nat.cast_one, zero_sub]

/-- The extractor's value is `Δα / Δc`. -/
theorem ext_value (hv : P.Valid) (hcq : 2 ^ p.chalLen ≤ P.q) {a a' : ℕ} {c c' : List Bool}
    (hc : c.length = p.chalLen) (hc' : c'.length = p.chalLen) (hne : c ≠ c') :
    (a + (P.q - 1) * a' % P.q) % P.q *
        ((val c + (P.q - 1) * val c' % P.q) % P.q) ^ (P.q - 2) % P.q % P.q =
      Schnorr.exw P a a' (Schnorr.cval c) (Schnorr.cval c') := by
  have := Schnorr.fact_q hv
  have hq := (DHImpl.valid_facts hv).2.1
  have hcne : (Schnorr.cval c : ZMod P.q) - Schnorr.cval c' ≠ 0 := by
    intro h0
    rw [sub_eq_zero, ZMod.natCast_eq_natCast_iff'] at h0
    have h1 := Schnorr.cval_lt c
    have h2 := Schnorr.cval_lt c'
    rw [hc] at h1
    rw [hc'] at h2
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h0
    exact hne (Schnorr.cval_inj c c' (by rw [hc, hc']) h0)
  rw [Schnorr.exw, Nat.mod_mod, ← ZMod.val_natCast]
  congr 1
  push_cast [ZMod.natCast_mod]
  rw [cast_qm1 _ (by omega), ← cval_eq_val c, ← cval_eq_val c', ← fermat_inv hcne]
  ring

/-- The simulator's value is `g^{α_z} / u^c`. -/
theorem sim_value (hv : P.Valid) (y : (Schnorr.rel P).Y) (e a : ℕ) :
    P.g ^ a % P.p * (y.val ^ e % P.p) ^ (P.p - 2) % P.p = Schnorr.simT P y.val e a := by
  have := Schnorr.fact_p hv
  have hy := Schnorr.stmt_ne_zero hv y
  rw [Schnorr.simT, ← ZMod.val_natCast]
  congr 1
  push_cast [ZMod.natCast_mod]
  rw [fermat_inv (pow_ne_zero _ hy)]

theorem Fpw_eq : Fpw P p = 4 * p.secBits + 4 * p.chalLen + 24 * P.width + 19 := by
  simp [Fpw, pw, SigmaProtocol.paramsWord, Schnorr.rel, Prog.length_frame, Prog.encodeTuple_cons,
    Prog.encodeTuple_nil, unary, DLog.bitsLE]
  ring

/-! #### The machines and their shapes -/

theorem cf_seq {p₁ p₂ : Prog 42} (h₁ : p₁.CoinFree) (h₂ : p₂.CoinFree) : (p₁ ⨾ p₂).CoinFree := by
  simp only [Prog.CoinFree, Prog.coinFreeB, Bool.and_eq_true] at *
  exact ⟨h₁, h₂⟩

theorem cf_emitW (o : Fin 42) (C : List Bool) : (emitW o C).CoinFree := coinFree_emitW o C
theorem cf_dropN (n : ℕ) : (dropN (0 : Fin 42) n).CoinFree := coinFree_dropN 0 n

variable (P)

/-- A bound on the primitives of the coins and the setups. -/
def Abd : ℕ := 3 * t + Fpw P p + 30 * P.width + 10 * p.chalLen + 10 * Sw P + 60
/-- A bound on the primitives of the outputs. -/
def Bbd : ℕ := 3 * P.width + 3 * Sw P + 30

theorem pcount_setupC : pcount (setupC P) = 7 * P.width + 14 := by
  simp only [setupC, pcount, pcount_emitW, DHImpl.len_Qw, DHImpl.len_ONEw, DHImpl.len_Mw,
    DHImpl.len_Gw, QM1w, QM2w, PM2w, length_toBits, DHImpl.W]; ring

theorem lf_setupC : (setupC P).LoopFree :=
  ⟨lf_emitW _ _, lf_emitW _ _, lf_emitW _ _, lf_emitW _ _, lf_emitW _ _, lf_emitW _ _, lf_emitW _ _⟩
theorem wf_setupC : (setupC P).WF :=
  ⟨wf_emitW _ _, wf_emitW _ _, wf_emitW _ _, wf_emitW _ _, wf_emitW _ _, wf_emitW _ _, wf_emitW _ _⟩
theorem cf_setupC : (setupC P).CoinFree :=
  cf_seq (cf_emitW _ _) (cf_seq (cf_emitW _ _) (cf_seq (cf_emitW _ _) (cf_seq (cf_emitW _ _)
    (cf_seq (cf_emitW _ _) (cf_seq (cf_emitW _ _) (cf_emitW _ _))))))

theorem len_pad (m : ℕ) : (pad P m).length ≤ P.width + 1 := by simp [pad, DHImpl.W]

theorem shape_P1 : Shape t (setupC P) coreP1 (postP1 P) (Abd P p t) (Bbd P) where
  lf_setup := lf_setupC P
  cf_setup := cf_setupC P
  wf_setup := wf_setupC P
  ng_core := rfl
  wf_core := ⟨WF.map uZ_inj ModArith.wf_mulModP, WF.map uA1_inj ModArith.wf_powModP⟩
  tbC_core := by simp only [coreP1, tbC, Prog.tbC_map, ModArith.tbC_mulModP, ModArith.tbC_powModP]; omega
  tbD_core := by simp only [coreP1, tbD, Prog.tbD_map, ModArith.tbD_mulModP, ModArith.tbD_powModP]; omega
  lf_post := ⟨lf_outG _ _ _, lf_outG _ _ _⟩
  cf_post := cf_seq (cf_outG _ _ _) (cf_outG _ _ _)
  wf_post := ⟨wf_outG _ _ _, wf_outG _ _ _⟩
  pc_pre := by rw [pcount_setupC, Abd]; omega
  pc_post := by simp only [postP1, pcount, pcount_outG, Bbd]; omega

theorem shape_P2 : Shape 0 (setupP2 P p) coreP2 (postP2 P) (Abd P p t) (Bbd P) where
  lf_setup := ⟨lf_setupC P, lf_dropN' _, lf_rd _ _ _, lf_dropN' _, lf_rd _ _ _, lf_rd _ _ _⟩
  cf_setup := cf_seq (cf_setupC P) (cf_seq (cf_dropN _) (cf_seq (cf_rd _ _ _) (cf_seq (cf_dropN _)
    (cf_seq (cf_rd _ _ _) (cf_rd _ _ _)))))
  wf_setup := ⟨wf_setupC P, wf_dropN _ _, wf_rd _ _ _, wf_dropN _ _, wf_rd _ _ _, wf_rd _ _ _⟩
  ng_core := rfl
  wf_core := ⟨WF.map uM2_inj ModArith.wf_mulModP, WF.map uS2_inj ModArith.wf_addModP⟩
  tbC_core := by simp only [coreP2, tbC, Prog.tbC_map, ModArith.tbC_mulModP, tbC_addModP]; omega
  tbD_core := by simp only [coreP2, tbD, Prog.tbD_map, ModArith.tbD_mulModP, tbD_addModP]; omega
  lf_post := lf_outG _ _ _
  cf_post := cf_outG _ _ _
  wf_post := wf_outG _ _ _
  pc_pre := by
    have := len_pad P (Sw P)
    simp only [setupP2, pcount, pcount_setupC, DHM.pcount_dropN, pcount_rd, List.length_nil, Abd]
    omega
  pc_post := by simp only [postP2, pcount_outG, Bbd]; omega

theorem pcount_emitB (b : Bool) : pcount (emitB b) = 4 := by
  simp [emitB, pcount_emitW, Prog.length_frame]

theorem shape_V : Shape 0 (setupV P p) coreV postV (Abd P p t) (Bbd P) where
  lf_setup := ⟨⟨lf_setupC P, lf_dropN' _, lf_rd _ _ _⟩, lf_chkN _ _ _ _, ⟨lf_emitW _ _, lf_rd _ _ _⟩,
    lf_chkN _ _ _ _, lf_emitW _ _⟩
  cf_setup := cf_seq (cf_seq (cf_setupC P) (cf_seq (cf_dropN _) (cf_rd _ _ _)))
    (cf_seq (cf_chkN _ _ _ _) (cf_seq (cf_seq (cf_emitW _ _) (cf_rd _ _ _))
      (cf_seq (cf_chkN _ _ _ _) (cf_emitW _ _))))
  wf_setup := ⟨⟨wf_setupC P, wf_dropN _ _, wf_rd _ _ _⟩, wf_chkN _ _ _ _, ⟨wf_emitW _ _, wf_rd _ _ _⟩,
    wf_chkN _ _ _ _, wf_emitW _ _⟩
  ng_core := rfl
  wf_core := ⟨WF.map uLT_inj wf_ltP, WF.map uLZ_inj wf_ltP, WF.map uVA_inj ModArith.wf_powModP,
    WF.map uVB_inj ModArith.wf_powModP⟩
  tbC_core := by simp only [coreV, tbC, Prog.tbC_map, tbC_ltP, ModArith.tbC_powModP]; omega
  tbD_core := by simp only [coreV, tbD, Prog.tbD_map, tbD_ltP, ModArith.tbD_powModP]; omega
  lf_post := ⟨trivial, ⟨⟨⟨⟨lf_emitW _ _, lf_emitW _ _⟩, lf_emitW _ _⟩, lf_emitW _ _⟩, lf_emitW _ _⟩⟩
  cf_post := by
    have h1 := cf_emitW 1 (MultiTapeTM.frame [true])
    have h2 := cf_emitW 1 (MultiTapeTM.frame [false])
    simp only [postV, emitB, Prog.CoinFree, Prog.coinFreeB, Bool.and_eq_true, Bool.true_and] at *
    exact ⟨⟨⟨⟨h1, h2⟩, h2⟩, h2⟩, h2⟩
  wf_post := ⟨trivial, ⟨⟨⟨⟨wf_emitW _ _, wf_emitW _ _⟩, wf_emitW _ _⟩, wf_emitW _ _⟩, wf_emitW _ _⟩⟩
  pc_pre := by
    have := len_pad P (Sw P)
    simp only [setupV, preV, restV, midV, pcount, pcount_setupC, DHM.pcount_dropN, pcount_rd,
      pcount_chkN, pcount_emitW, List.length_nil, List.length_singleton, Abd]
    omega
  pc_post := by simp only [postV, pcount, pcount_emitB, Bbd]; omega

theorem shape_E : Shape 0 (setupE P p) coreE (postE P) (Abd P p t) (Bbd P) where
  lf_setup := ⟨lf_setupC P, lf_dropN' _, lf_dropN' _, lf_rd _ _ _, lf_rd _ _ _, lf_rd _ _ _,
    lf_rd _ _ _⟩
  cf_setup := cf_seq (cf_setupC P) (cf_seq (cf_dropN _) (cf_seq (cf_dropN _) (cf_seq (cf_rd _ _ _)
    (cf_seq (cf_rd _ _ _) (cf_seq (cf_rd _ _ _) (cf_rd _ _ _))))))
  wf_setup := ⟨wf_setupC P, wf_dropN _ _, wf_dropN _ _, wf_rd _ _ _, wf_rd _ _ _, wf_rd _ _ _,
    wf_rd _ _ _⟩
  ng_core := rfl
  wf_core := ⟨WF.map uE1_inj ModArith.wf_mulModP, WF.map uE2_inj ModArith.wf_addModP,
    WF.map uE3_inj ModArith.wf_mulModP, WF.map uE4_inj ModArith.wf_addModP,
    WF.map uE5_inj ModArith.wf_powModP, WF.map uE6_inj ModArith.wf_mulModP⟩
  tbC_core := by
    simp only [coreE, tbC, Prog.tbC_map, ModArith.tbC_mulModP, tbC_addModP, ModArith.tbC_powModP]
    omega
  tbD_core := by
    simp only [coreE, tbD, Prog.tbD_map, ModArith.tbD_mulModP, tbD_addModP, ModArith.tbD_powModP]
    omega
  lf_post := lf_outG _ _ _
  cf_post := cf_outG _ _ _
  wf_post := wf_outG _ _ _
  pc_pre := by
    have := len_pad P (Sw P)
    have := len_pad P p.chalLen
    simp only [setupE, pcount, pcount_setupC, DHM.pcount_dropN, pcount_rd, List.length_nil, Abd]
    omega
  pc_post := by simp only [postE, pcount_outG, Bbd]; omega

theorem shape_S : Shape t (setupS P p) coreS (postS P) (Abd P p t) (Bbd P) where
  lf_setup := ⟨lf_setupC P, lf_dropN' _, lf_rd _ _ _, lf_rd _ _ _⟩
  cf_setup := cf_seq (cf_setupC P) (cf_seq (cf_dropN _) (cf_seq (cf_rd _ _ _) (cf_rd _ _ _)))
  wf_setup := ⟨wf_setupC P, wf_dropN _ _, wf_rd _ _ _, wf_rd _ _ _⟩
  ng_core := rfl
  wf_core := ⟨WF.map uZ_inj ModArith.wf_mulModP, WF.map uS1_inj ModArith.wf_powModP,
    WF.map uSB_inj ModArith.wf_powModP, WF.map uST_inj ModArith.wf_powModP⟩
  tbC_core := by simp only [coreS, tbC, Prog.tbC_map, ModArith.tbC_mulModP, ModArith.tbC_powModP]; omega
  tbD_core := by simp only [coreS, tbD, Prog.tbD_map, ModArith.tbD_mulModP, ModArith.tbD_powModP]; omega
  lf_post := ⟨lf_outG _ _ _, lf_outG _ _ _⟩
  cf_post := cf_seq (cf_outG _ _ _) (cf_outG _ _ _)
  wf_post := ⟨wf_outG _ _ _, wf_outG _ _ _⟩
  pc_pre := by
    simp only [setupS, pcount, pcount_setupC, DHM.pcount_dropN, pcount_rd, List.length_nil,
      List.length_singleton, Abd]
    omega
  pc_post := by simp only [postS, pcount, pcount_outG, Bbd]; omega

/-- **Schnorr's implementation**: `P₁`, `P₂`, `V`, `Ext`, `Sim` as tape programs with the bounded
loader for inputs of at most `nIn` bits. -/
noncomputable def impl : Impl SigmaProtocol.sig where
  machine a :=
    if a = SigmaProtocol.Alg.commit then machB t (setupC P) coreP1 (postP1 P) (nIn P p)
    else if a = SigmaProtocol.Alg.respond then machB 0 (setupP2 P p) coreP2 (postP2 P) (nIn P p)
    else if a = SigmaProtocol.Alg.verify then machB 0 (setupV P p) coreV postV (nIn P p)
    else if a = SigmaProtocol.Alg.extract then machB 0 (setupE P p) coreE (postE P) (nIn P p)
    else machB t (setupS P p) coreS (postS P) (nIn P p)
  deterministic a h := by
    fin_cases a
    · simp [SigmaProtocol.sig, SigmaProtocol.Alg.commit] at h
    · simp [SigmaProtocol.sig, SigmaProtocol.Alg.commit, SigmaProtocol.Alg.respond] at h
    · exact deterministic_machB (shape_V P p t) _
    · exact deterministic_machB (shape_E P p t) _
    · simp [SigmaProtocol.sig, SigmaProtocol.Alg.commit, SigmaProtocol.Alg.respond,
        SigmaProtocol.Alg.verify, SigmaProtocol.Alg.extract] at h

/-! #### The laws -/

variable {P}

theorem m_commit : (impl P p t).machine SigmaProtocol.Alg.commit =
    machB t (setupC P) coreP1 (postP1 P) (nIn P p) := by
  simp [impl, SigmaProtocol.Alg.commit]
theorem m_respond : (impl P p t).machine SigmaProtocol.Alg.respond =
    machB 0 (setupP2 P p) coreP2 (postP2 P) (nIn P p) := by
  simp [impl, SigmaProtocol.Alg.commit, SigmaProtocol.Alg.respond]
theorem m_verify : (impl P p t).machine SigmaProtocol.Alg.verify =
    machB 0 (setupV P p) coreV postV (nIn P p) := by
  simp [impl, SigmaProtocol.Alg.commit, SigmaProtocol.Alg.respond, SigmaProtocol.Alg.verify]
theorem m_extract : (impl P p t).machine SigmaProtocol.Alg.extract =
    machB 0 (setupE P p) coreE (postE P) (nIn P p) := by
  simp [impl, SigmaProtocol.Alg.commit, SigmaProtocol.Alg.respond, SigmaProtocol.Alg.verify,
    SigmaProtocol.Alg.extract]
theorem m_simulate : (impl P p t).machine SigmaProtocol.Alg.simulate =
    machB t (setupS P p) coreS (postS P) (nIn P p) := by
  simp [impl, SigmaProtocol.Alg.commit, SigmaProtocol.Alg.respond, SigmaProtocol.Alg.verify,
    SigmaProtocol.Alg.extract, SigmaProtocol.Alg.simulate]

theorem len_bound {rest : List (List Bool)} (h : (encodeTuple rest).length ≤ 8 * P.width +
    4 * p.chalLen + 8) :
    (encodeTuple (SigmaProtocol.paramsWord (Schnorr.rel P) p :: rest)).length ≤ nIn P p + 1 := by
  rw [frame_append, List.length_append, nIn]
  have : (MultiTapeTM.frame (SigmaProtocol.paramsWord (Schnorr.rel P) p)).length = Fpw P p := rfl
  omega

theorem chal_lt_W (hv : P.Valid) (hcq : 2 ^ p.chalLen ≤ P.q) : p.chalLen < DHImpl.W P := by
  have h1 := q_lt_W hv
  exact (Nat.pow_lt_pow_iff_right (by norm_num)).mp (lt_of_le_of_lt hcq h1)

theorem law_commit (hv : P.Valid) (x : (Schnorr.rel P).X) (y : (Schnorr.rel P).Y) :
    SigmaProtocol.commit (R := Schnorr.rel P) p (impl P p t) x y =
      (NumberKit.expSampler P.q t).map fun a =>
        (Schnorr.grp P (Schnorr.gen P ^ a).val, Schnorr.sc P a) := by
  have hSw := Sw_le hv
  have hx : ((Schnorr.rel P).encX x).length = Sw P := length_sc _
  have hy : ((Schnorr.rel P).encY y).length = P.width := length_grp _
  rw [SigmaProtocol.commit, DHImpl.out2_of_run (impl P p t) SigmaProtocol.Alg.commit _ _
    (BitString.uniformList t) (fun u => Schnorr.grp P (Schnorr.gen P ^ (val u % P.q)).val)
    (fun u => Schnorr.sc P (val u % P.q)) rfl ?_]
  · exact DHImpl.map_coins t P.q (fun a => (Schnorr.grp P (Schnorr.gen P ^ a).val, Schnorr.sc P a))
  · rw [m_commit, run_machB (shape_P1 P p t), List.take_of_length_le (len_bound p (by
      simp [Prog.encodeTuple_cons, Prog.encodeTuple_nil, Prog.length_frame, hx, hy]; omega))]
    congr 1
    funext u
    exact out_P1 hv _ u

theorem law_respond (hv : P.Valid) (x : (Schnorr.rel P).X) (y : (Schnorr.rel P).Y) (a : ℕ)
    (ha : a < P.q) (c : List Bool) (hc : SigmaProtocol.IsChal p c) :
    SigmaProtocol.respond (R := Schnorr.rel P) p (impl P p t) x y (Schnorr.sc P a) c =
      PMF.pure (Schnorr.sc P ((a + x.val * Schnorr.cval c) % P.q)) := by
  have hSw := Sw_le hv
  have hSW := Sw_lt_W hv
  have hc' : c.length = p.chalLen := hc
  have hx : ((Schnorr.rel P).encX x).length = Sw P := length_sc _
  have hy : ((Schnorr.rel P).encY y).length = P.width := length_grp _
  have hxq : x.val < P.q := by have := x.isLt; have := (DHImpl.valid_facts hv).2.1; omega
  have hxv : val ((Schnorr.rel P).encX x) = x.val := val_sc hv hxq
  refine DHImpl.out1_of_run (impl P p t) SigmaProtocol.Alg.respond _ _ _ rfl ?_
  rw [m_respond, run_machB (shape_P2 P p t), BitString.uniformList_zero, PMF.pure_map,
    List.take_of_length_le (len_bound p (by
      simp [Prog.encodeTuple_cons, Prog.encodeTuple_nil, Prog.length_frame, hx, hy, length_sc, hc']
      omega))]
  congr 1
  simp only [show SigmaProtocol.paramsWord (Schnorr.rel P) p = pw P p from rfl]
  obtain ⟨hB, hC, h1, h10, h11, h12⟩ := setup_P2 p ((Schnorr.rel P).encX x) _ (Schnorr.sc P a) c []
    hy hx (length_sc a) hc'
  rw [out_core_P2 hv _ hB hC (by rw [h10]; exact length_pad_app hx hSW.le)
    (by rw [h10, val_pad_app, hxv]; exact hxq)
    (by rw [h11]; exact length_pad_app (length_sc a) hSW.le)
    (by rw [h11, val_pad_app, val_sc hv ha]; exact ha), h1, h10, h11, h12, val_pad_app,
    val_pad_app, val_sc hv ha, hxv, ← cval_eq_val, ← sc_eq]
  simp [Prog.encodeTuple_cons, Prog.encodeTuple_nil]

open Classical in
theorem law_verify (hv : P.Valid) (y : (Schnorr.rel P).Y) (u c z : List Bool)
    (hc : SigmaProtocol.IsChal p c) :
    SigmaProtocol.Accepting (R := Schnorr.rel P) p (impl P p t) y u c z ↔
      Schnorr.Acc P y.val u c z := by
  have hc' : c.length = p.chalLen := hc
  have hrun : ((impl P p t).machine SigmaProtocol.Alg.verify).run
      (encodeTuple (SigmaProtocol.paramsWord (Schnorr.rel P) p ::
        [(Schnorr.rel P).encY y, u, c, z])) =
      PMF.pure (encodeTuple [[decide (Schnorr.Acc P y.val u c z)]]) := by
    rw [m_verify, run_machB (shape_V P p t), BitString.uniformList_zero, PMF.pure_map]
    refine congrArg PMF.pure ?_
    simp only [show SigmaProtocol.paramsWord (Schnorr.rel P) p = pw P p from rfl,
      show (Schnorr.rel P).encY y = Schnorr.grp P y.val from rfl]
    rw [out_V p hv y u c z hc', Prog.encodeTuple_cons, Prog.encodeTuple_nil, List.append_nil]
  rw [SigmaProtocol.Accepting, SigmaProtocol.verify,
    DHImpl.out1_of_run (impl P p t) SigmaProtocol.Alg.verify _ _ _ rfl hrun, PMF.pure_apply, encBit]
  by_cases h : Schnorr.Acc P y.val u c z
  · rw [decide_eq_true h]; simp only [if_true, true_iff]; exact h
  · rw [decide_eq_false h]
    simp only [List.cons.injEq, Bool.true_eq_false, false_and, if_false, zero_ne_one, false_iff]
    exact h

theorem law_extract (hv : P.Valid) (hcq : 2 ^ p.chalLen ≤ P.q) (y : (Schnorr.rel P).Y)
    (c c' : List Bool) (a a' b : ℕ) (ha : a < P.q) (ha' : a' < P.q)
    (hc : SigmaProtocol.IsChal p c) (hc' : SigmaProtocol.IsChal p c') (hne : c ≠ c') :
    SigmaProtocol.extract (R := Schnorr.rel P) p (impl P p t) y (Schnorr.grp P b) c
        (Schnorr.sc P a) c' (Schnorr.sc P a') =
      PMF.pure (Schnorr.sc P (Schnorr.exw P a a' (Schnorr.cval c) (Schnorr.cval c'))) := by
  have hSw := Sw_le hv
  have hSW := Sw_lt_W hv
  have hc1 : c.length = p.chalLen := hc
  have hc2 : c'.length = p.chalLen := hc'
  have hy : ((Schnorr.rel P).encY y).length = P.width := length_grp _
  have hlW := chal_lt_W p hv hcq
  refine DHImpl.out1_of_run (impl P p t) SigmaProtocol.Alg.extract _ _ _ rfl ?_
  rw [m_extract, run_machB (shape_E P p t), BitString.uniformList_zero, PMF.pure_map,
    List.take_of_length_le (len_bound p (by
      simp [Prog.encodeTuple_cons, Prog.encodeTuple_nil, Prog.length_frame, hy, length_sc,
        length_grp, hc1, hc2]
      omega))]
  congr 1
  simp only [show SigmaProtocol.paramsWord (Schnorr.rel P) p = pw P p from rfl]
  obtain ⟨hB, hC, h1, h10, h11, h12, h13⟩ := setup_E p _ (Schnorr.grp P b) c (Schnorr.sc P a) c'
    (Schnorr.sc P a') [] hy (length_grp b) hc1 (length_sc a) hc2 (length_sc a')
  have hcv : val c < P.q := lt_of_lt_of_le (hc1 ▸ val_lt c) hcq
  rw [out_core_E hv _ hB hC (by rw [h10]; exact length_pad_app (length_sc a) hSW.le)
    (by rw [h10, val_pad_app, val_sc hv ha]; exact ha)
    (by rw [h12]; exact length_pad_app hc1 hlW.le) (by rw [h12, val_pad_app]; exact hcv),
    h1, h10, h11, h12, h13, val_pad_app, val_pad_app, val_sc hv ha, val_sc hv ha',
    ext_value p hv hcq hc1 hc2 hne, ← sc_eq]
  simp [Prog.encodeTuple_cons, Prog.encodeTuple_nil]

theorem law_simulate (hv : P.Valid) (y : (Schnorr.rel P).Y) (c : List Bool)
    (hc : SigmaProtocol.IsChal p c) :
    SigmaProtocol.simulate (R := Schnorr.rel P) p (impl P p t) y c =
      (NumberKit.expSampler P.q t).map fun a =>
        (Schnorr.grp P (Schnorr.simT P y.val (Schnorr.cval c) a), Schnorr.sc P a) := by
  have hc' : c.length = p.chalLen := hc
  have hy : ((Schnorr.rel P).encY y).length = P.width := length_grp _
  rw [SigmaProtocol.simulate, DHImpl.out2_of_run (impl P p t) SigmaProtocol.Alg.simulate _ _
    (BitString.uniformList t)
    (fun u => Schnorr.grp P (Schnorr.simT P y.val (Schnorr.cval c) (val u % P.q)))
    (fun u => Schnorr.sc P (val u % P.q)) rfl ?_]
  · exact DHImpl.map_coins t P.q
      (fun a => (Schnorr.grp P (Schnorr.simT P y.val (Schnorr.cval c) a), Schnorr.sc P a))
  · rw [m_simulate, run_machB (shape_S P p t), List.take_of_length_le (len_bound p (by
      simp [Prog.encodeTuple_cons, Prog.encodeTuple_nil, Prog.length_frame, hy, hc']; omega))]
    congr 1
    funext u
    simp only [show SigmaProtocol.paramsWord (Schnorr.rel P) p = pw P p from rfl]
    obtain ⟨hB, hC, h1, h2, h11, h12⟩ := setup_S p _ c u hy hc'
    have hyv : val ((Schnorr.rel P).encY y) = y.val := val_grp y.2.1
    rw [out_core_S hv _ hB hC (by rw [h11]; simp [hy, DHImpl.W])
      (by rw [h11, val_append_false, hyv]; exact stmt_lt y hv), h1, h2, h11, h12,
      val_append_false, hyv, sim_value hv y, ← cval_eq_val, ← grp_eq, ← sc_eq]
    simp [Prog.encodeTuple_cons, Prog.encodeTuple_nil]

/-- **The implementation has Schnorr's laws** with `t` coins per sampled exponent. -/
theorem laws (hv : P.Valid) (hcq : 2 ^ p.chalLen ≤ P.q) : Schnorr.Laws P p t (impl P p t) where
  commit := law_commit p t hv
  respond := law_respond p t hv
  verify := law_verify p t hv
  extract := by
    intro y u c z c' z' a a' b ha ha' _ hu hz hz' hc hc' hne
    subst hu hz hz'
    exact law_extract p t hv hcq y c c' a a' b ha ha' hc hc' hne
  simulate := law_simulate p t hv

/-! #### The cost -/

theorem mach_cost_le {t' : ℕ} {setup core post : Prog 42} {A B : ℕ}
    (h : Shape t' setup core post A B) (hcs : core.size ≤ 62000) (n Y Z : ℕ)
    (hY : n + A + B + 2 ≤ Y) (hZ : 60 * A + 60 * B + 62000 + n + 5 ≤ Z) :
    (machB t' setup core post n).time + (machB t' setup core post n).descLen ≤
      8018 * Y ^ 4 + 1038 * 3 ^ 42 * Z ^ 2 := by
  have h1 := (time_machB_le h n).trans (clockB_le hY)
  have h2 := size_mprog_le h
  rw [descLen_machB]
  have h3 := descLen_le (S := (mprog t' setup core post).size + (n + 3) + 2) (Z := Z) (by omega)
  omega

theorem size_coreP1 : coreP1.size ≤ 62000 := by
  simp only [coreP1, Prog.size, Prog.size_map, (ModArith.bounds_mulModP 0).2.2,
    (ModArith.bounds_powModP 0).2.2]; omega
theorem size_coreP2 : coreP2.size ≤ 62000 := by
  simp only [coreP2, Prog.size, Prog.size_map, (ModArith.bounds_mulModP 0).2.2,
    (ModArith.bounds_addModP 0).2.2]; omega
theorem size_coreV : coreV.size ≤ 62000 := by
  simp only [coreV, Prog.size, Prog.size_map, size_ltP, (ModArith.bounds_powModP 0).2.2]; omega
theorem size_coreE : coreE.size ≤ 62000 := by
  simp only [coreE, Prog.size, Prog.size_map, (ModArith.bounds_mulModP 0).2.2,
    (ModArith.bounds_addModP 0).2.2, (ModArith.bounds_powModP 0).2.2]; omega
theorem size_coreS : coreS.size ≤ 62000 := by
  simp only [coreS, Prog.size, Prog.size_map, (ModArith.bounds_mulModP 0).2.2,
    (ModArith.bounds_powModP 0).2.2]; omega

/-- The constant of the cost bound. -/
def costC : ℕ := 5 * 8018 * 160 ^ 4 + 5 * 1038 * 3 ^ 42 * 70000 ^ 2

/-- **The cost of the implementation** is at most `costC · (w + t + λ + ℓ + 1)^4`. -/
theorem cost_le (hv : P.Valid) : SigmaProtocol.cost (impl P p t) ≤
    costC * (P.width + t + p.secBits + p.chalLen + 1) ^ 4 := by
  set X := P.width + t + p.secBits + p.chalLen + 1 with hX
  have hF := Fpw_eq (P := P) p
  have hS := Sw_le hv
  have hY : nIn P p + Abd P p t + Bbd P + 2 ≤ 160 * X := by
    simp only [nIn, Abd, Bbd]; omega
  have hZ : 60 * Abd P p t + 60 * Bbd P + 62000 + nIn P p + 5 ≤ 70000 * X := by
    simp only [nIn, Abd, Bbd]; omega
  have c1 := mach_cost_le (shape_P1 P p t) size_coreP1 _ _ _ hY hZ
  have c2 := mach_cost_le (shape_P2 P p t) size_coreP2 _ _ _ hY hZ
  have c3 := mach_cost_le (shape_V P p t) size_coreV _ _ _ hY hZ
  have c4 := mach_cost_le (shape_E P p t) size_coreE _ _ _ hY hZ
  have c5 := mach_cost_le (shape_S P p t) size_coreS _ _ _ hY hZ
  have e0 : (impl P p t).machine 0 = machB t (setupC P) coreP1 (postP1 P) (nIn P p) := m_commit p t
  have e1 : (impl P p t).machine 1 = machB 0 (setupP2 P p) coreP2 (postP2 P) (nIn P p) :=
    m_respond p t
  have e2 : (impl P p t).machine 2 = machB 0 (setupV P p) coreV postV (nIn P p) := m_verify p t
  have e3 : (impl P p t).machine 3 = machB 0 (setupE P p) coreE (postE P) (nIn P p) := m_extract p t
  have e4 : (impl P p t).machine 4 = machB t (setupS P p) coreS (postS P) (nIn P p) := m_simulate p t
  rw [SigmaProtocol.cost, Fin.sum_univ_five, e0, e1, e2, e3, e4]
  have p1 : (160 * X) ^ 4 = 160 ^ 4 * X ^ 4 := by ring
  have p2 : (70000 * X) ^ 2 ≤ 70000 ^ 2 * X ^ 4 := by
    rw [mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by norm_num))
  have q2 : 1038 * 3 ^ 42 * (70000 * X) ^ 2 ≤ 1038 * 3 ^ 42 * (70000 ^ 2 * X ^ 4) :=
    Nat.mul_le_mul_left _ p2
  rw [p1] at c1 c2 c3 c4 c5
  unfold costC
  nlinarith

end SchnorrImpl

/-- **`Foundations.Schnorr.machines_exist`**, proved: explicit machines with Schnorr's laws and
cost at most `costC · (w + t + λ + ℓ + 1)^4`. -/
theorem machines_exist :
    ∃ C d : ℕ, ∀ (P : DLog.ZpParams) (p : SigmaProtocol.Params) (t : ℕ), P.Valid →
      2 ^ p.chalLen ≤ P.q →
      ∃ impl : Impl SigmaProtocol.sig, Schnorr.Laws P p t impl ∧
        SigmaProtocol.cost impl ≤ C * (P.width + t + p.secBits + p.chalLen + 1) ^ d :=
  ⟨SchnorrImpl.costC, 4, fun P p t hv hcq =>
    ⟨SchnorrImpl.impl P p t, SchnorrImpl.laws p t hv hcq, SchnorrImpl.cost_le p t hv⟩⟩

end Foundations.SchnorrM
