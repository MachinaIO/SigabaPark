import Definitions.Def_Foundations_ModArith
import Definitions.Def_Foundations_Impl_DH
import SigabaNeoStd.Lattices.CoinsUniform

/-!
# Explicit machines for Diffie–Hellman key exchange in `Z_p^*`

Boneh–Shoup (v0.6), Section 10.4, Fig. 10.2 (p. 408): the machines `A₁`, `B`, `A₂` of the
Diffie–Hellman protocol over the order-`q` subgroup `⟨g⟩` of `Z_p^*`, as tape programs, with the
output laws `DH.Laws P p impl (expSampler q t) st` of `Def_Foundations_Impl_DH` (`DHImpl.laws`) and
a polynomial cost (`DHImpl.cost_le`). Together they prove `Foundations.DH.machines_exist`.

## Encodings

`w = P.width = ⌊log₂ p⌋ + 1`; group elements are `P.elt α = bitsLE w (g^α mod p)` (`w` bits,
little-endian; `bitsLE_eq_toBits`). The arithmetic registers have `W = w + 1` bits, so that
`2p ≤ 2^W` (`two_p_le`), as `Def_Foundations_ModArith` requires; outputs are the `w` low bits of a
register (`take_W`). Alice's state is `st α = bitsLE w α` (`α < q < 2^w`).

## The machines (34 tapes; `0` input, `1` output)

Each is `mach t setup core post n A B` (`Kit.machineC` of `mprog = (coins ⨾ setup) ⨾ (core ⨾ post)`):
`t` fair coins onto tape `2` (`coinsP`, `law_coinsP`), a loop-free `setup` writing the constants
`q, 1, p, g mod p` (tapes `3 … 6`) and parsing the input frames (`unframeN`), the arithmetic `core`
(placed `mulModP`/`powModP`, `uRed`, `uPowG`, `uPowX`, scratch `11 … 33`), and a loop-free `post`
framing the results onto tape `1` (`outP`).

* `A₁` (`alice1M`): `E := (1 · R) mod q` (`= α`), `8 := g^E mod p`; output `(g^α, st α)`
  (`out_A1`).
* `B` (`bobM`): parse `m₁ = g^α`; `E := R mod q` (`= β`), `8 := g^β mod p`, `9 := m₁^β mod p`;
  output `(g^β, g^{αβ mod q})` (`out_B`, using `dh_key`: `g^q ≡ 1` gives
  `(g^α mod p)^β mod p = g^{αβ mod q} mod p`).
* `A₂` (`alice2M`, no coins): parse `st α` and `m₂ = g^β`; `9 := m₂^α mod p`; output
  `g^{αβ mod q}` (`out_A2`).

`run_mach`: the output law of such a machine is the law of the deterministic run on the `t` coins
`u ← uniformList t`; `map_val_uniformList`: `val u` is uniform on `[0, 2^t)`, so reducing it mod
`q` is exactly `NumberKit.expSampler q t` (`map_coins`).

## Cost

Clock `clockOf n A B = (2n+2) + A(2(n+A)+5) + 4000 (n+A+1)^4 + B(2(n+A+B)+5) + (2(n+A+B)+2)`
(`timeBound_le_mprog`: loop-free parts by primitive count, the core by the `NoGrow` bound
`tbC (L+1)^tbD`, `tbC ≤ 4000`, `tbD = 4`), with `n = |frame pw| + 4w + 2`,
`A = 3t + |frame pw| + 10w + 20`, `B = 6w + 6`. With `X = w + t + λ + κ + 1`: clock
`≤ 4018 (40X)^4`, each description length `≤ 846 · 3^34 · (46000 X)^2`, so
`KeyExchange.cost ≤ costC · X^4`, `costC = 3 · 4018 · 40^4 + 3 · 846 · 3^34 · 46000^2`
(`cost_le`). The constant is dominated by the description length of a 34-tape machine
(`3^34` symbol combinations per state); it is not optimized.
-/

namespace Foundations.DHM

open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo Cslib Turing
open SigabaNeo.Tape.Prog
open scoped ENNReal

variable {k : ℕ}

/-! ### Loop-free pieces -/

/-- `m` rounds of: flip a coin onto `b`, append it to `r`, clear `b`. -/
def coinsP (r b : Fin k) : ℕ → Prog k
  | 0 => .prim (.copy r r)
  | m + 1 => .seq (coinsP r b m) (.seq (.coin b) (.seq (.prim (.snocHead r b)) (.prim (.clear b))))

theorem law_coin' (i : Fin k) (s : Store k) :
    Prog.law (.coin i) s =
      (Probability.PMF.uniformOfFintype Bool).map fun x => Function.update s i [x] := by
  simp [Prog.law, Prog.denote]

/-- **The law of `coinsP`**: `m` fair bits appended to `r` (with `b` blank). -/
theorem law_coinsP {r b : Fin k} (hrb : r ≠ b) : ∀ (m : ℕ) (s : Store k), s b = [] →
    Prog.law (coinsP r b m) s =
      (BitString.uniformList m).map fun u => Function.update s r (s r ++ u)
  | 0, s, _ => by
    rw [coinsP, Prog.law_prim, BitString.uniformList_zero, PMF.pure_map]
    simp [Prim.apply]
  | m + 1, s, hb => by
    rw [coinsP, Prog.law_seq, law_coinsP hrb m s hb, PMF.bind_map, BitString.uniformList_snoc,
      PMF.map_bind]
    congr 1
    funext u
    simp only [Function.comp_apply, PMF.map_comp]
    rw [Prog.law_seq, law_coin', PMF.bind_map]
    rw [← PMF.bind_pure_comp]
    congr 1
    funext x
    simp only [Function.comp_apply, Prog.law_seq, Prog.law_prim, PMF.pure_bind, Prim.apply]
    congr 1
    funext t
    simp only [Function.update_apply]
    by_cases htb : t = b
    · subst htb
      simp [hrb.symm, hb]
    · by_cases htr : t = r
      · subst htr; simp [hrb]
      · simp [htb, htr]

/-- Read one frame of `n` bits from tape `x` onto the end of tape `o`. -/
def unframeN (o x : Fin k) : ℕ → Prog k
  | 0 => .prim (.tail x)
  | n + 1 => .seq (.prim (.tail x)) (.seq (.prim (.snocHead o x)) (.seq (.prim (.tail x))
      (unframeN o x n)))

theorem run_unframeN {o x : Fin k} (hox : o ≠ x) : ∀ (u r : List Bool) (s : Store k),
    s x = MultiTapeTM.frame u ++ r →
    Prog.run (unframeN o x u.length) s =
      Function.update (Function.update s o (s o ++ u)) x r
  | [], r, s, h => by
    rw [NumberKit.frame_eq] at h
    simp only [List.length_nil, unframeN, run_tail, h]
    funext i
    by_cases hi : i = x
    · subst hi; simp [NumberKit.frameBody]
    · by_cases ho : i = o
      · subst ho; simp [hi]
      · simp [hi, ho]
  | b :: u, r, s, h => by
    rw [NumberKit.frame_eq] at h
    simp only [List.length_cons, unframeN, run_seq, run_tail, run_prim, Prim.apply]
    rw [run_unframeN hox u r _ (by simp [hox.symm, h, NumberKit.frameBody, NumberKit.frame_eq])]
    funext i
    by_cases hi : i = x
    · subst hi; simp
    · by_cases ho : i = o
      · subst ho; simp [hox, h, NumberKit.frameBody]
      · simp [hi, ho]

/-! ### Structure: loop-free, coin-free, number of primitives -/

theorem lf_emitW (o : Fin k) : ∀ C : List Bool, (NumberKit.emitW o C).LoopFree
  | [] => trivial
  | _ :: bs => ⟨trivial, lf_emitW o bs⟩

theorem pcount_emitW (o : Fin k) : ∀ C : List Bool, pcount (NumberKit.emitW o C) = C.length + 1
  | [] => rfl
  | _ :: bs => by
    simp only [NumberKit.emitW, pcount, pcount_emitW o bs, List.length_cons]; ring

theorem lf_dropN (x : Fin k) : ∀ n, (NumberKit.dropN x n).LoopFree
  | 0 => trivial
  | n + 1 => ⟨trivial, lf_dropN x n⟩

theorem pcount_dropN (x : Fin k) : ∀ n, pcount (NumberKit.dropN x n) = n + 1
  | 0 => rfl
  | n + 1 => by simp only [NumberKit.dropN, pcount, pcount_dropN x n]; ring

theorem lf_frameMoveN (o x : Fin k) : ∀ n, (NumberKit.frameMoveN o x n).LoopFree
  | 0 => trivial
  | n + 1 => ⟨trivial, trivial, trivial, lf_frameMoveN o x n⟩

theorem pcount_frameMoveN (o x : Fin k) : ∀ n, pcount (NumberKit.frameMoveN o x n) = 3 * n + 1
  | 0 => rfl
  | n + 1 => by simp only [NumberKit.frameMoveN, pcount, pcount_frameMoveN o x n]; ring

theorem lf_unframeN (o x : Fin k) : ∀ n, (unframeN o x n).LoopFree
  | 0 => trivial
  | n + 1 => ⟨trivial, trivial, trivial, lf_unframeN o x n⟩

theorem pcount_unframeN (o x : Fin k) : ∀ n, pcount (unframeN o x n) = 3 * n + 1
  | 0 => rfl
  | n + 1 => by simp only [unframeN, pcount, pcount_unframeN o x n]; ring

theorem cf_unframeN (o x : Fin k) : ∀ n, (unframeN o x n).CoinFree
  | 0 => rfl
  | n + 1 => by simpa [Prog.CoinFree, unframeN, Prog.coinFreeB] using cf_unframeN o x n

theorem wf_unframeN (o x : Fin k) : ∀ n, (unframeN o x n).WF
  | 0 => trivial
  | n + 1 => ⟨trivial, trivial, trivial, wf_unframeN o x n⟩

theorem lf_coinsP (r b : Fin k) : ∀ m, (coinsP r b m).LoopFree
  | 0 => trivial
  | m + 1 => ⟨lf_coinsP r b m, trivial, trivial, trivial⟩

theorem pcount_coinsP (r b : Fin k) : ∀ m, pcount (coinsP r b m) = 3 * m + 1
  | 0 => rfl
  | m + 1 => by simp only [coinsP, pcount, pcount_coinsP r b m]; ring

theorem wf_coinsP (r b : Fin k) : ∀ m, (coinsP r b m).WF
  | 0 => trivial
  | m + 1 => ⟨wf_coinsP r b m, trivial, trivial, trivial⟩

/-- **States of a loop-free program**: at most `60` per primitive. -/
theorem size_le_of_loopFree : ∀ {p : Prog k}, p.LoopFree → p.size ≤ 60 * pcount p
  | .prim q, _ => by cases q <;> simp [Prog.size, Prim.pad, pcount]
  | .coin _, _ => by simp [Prog.size, pcount]
  | .seq _ _, h => by
    have := size_le_of_loopFree h.1; have := size_le_of_loopFree h.2
    simp only [Prog.size, pcount]; omega
  | .ifBlank _ _ _, h => by
    have := size_le_of_loopFree h.1; have := size_le_of_loopFree h.2
    simp only [Prog.size, pcount]; omega
  | .ifBit _ _ _, h => by
    have := size_le_of_loopFree h.1; have := size_le_of_loopFree h.2
    simp only [Prog.size, pcount]; omega
  | .loop _ _, h => h.elim

/-! ### Uniform words and uniform numbers -/

/-- `t` fair coins read as a number are uniform on `{0, …, 2^t − 1}`. -/
theorem map_val_uniformList (t : ℕ) :
    (BitString.uniformList t).map val =
      (Probability.PMF.uniformOfFintype (Fin (2 ^ t))).map Fin.val := by
  have hinj : Function.Injective fun r : Fin t → Bool => val (List.ofFn r) := by
    intro r r' h
    exact List.ofFn_injective (eq_of_val_eq (by simp) h)
  let e : (Fin t → Bool) ≃ Fin (2 ^ t) :=
    Equiv.ofBijective (fun r => ⟨val (List.ofFn r), by simpa using val_lt (List.ofFn r)⟩)
      ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨fun r r' h => hinj (congrArg Fin.val h), by simp⟩)
  rw [BitString.uniformList, PMF.map_comp, ← Probability.PMF.uniformOfFintype_map_equiv e,
    PMF.map_comp]
  rfl

/-! ### Machines: coins, a loop-free setup, an arithmetic core, a loop-free output -/

/-- The shape of the machines: draw `t` coins onto tape `2` (helper tape `11`), run the loop-free
`setup`, the arithmetic `core`, the loop-free `post`; 34 tapes, input on `0`, output on `1`. -/
def mprog (t : ℕ) (setup core post : Prog 34) : Prog 34 :=
  (coinsP 2 11 t ⨾ setup) ⨾ (core ⨾ post)

/-- The closed-form clock for inputs at most `n` long, when the coins and the setup have at most
`A` primitives, the output at most `B`, and the core has time at most `4000 (L + 1)^4`. -/
def clockOf (n A B : ℕ) : ℕ :=
  (2 * n + 2) + (A * (2 * (n + A) + 5) + 4000 * (n + A + 1) ^ 4 + B * (2 * (n + A + B) + 5)) +
    (2 * (n + A + B) + 2)

/-- The machine of `mprog t setup core post` with the clock `clockOf n A B`. -/
noncomputable def mach (t : ℕ) (setup core post : Prog 34) (n A B : ℕ) : Machine :=
  Kit.machineC (.prog (mprog t setup core post)) 0 1 (clockOf n A B)

/-- The hypotheses on the pieces of a machine. -/
structure Shape (t : ℕ) (setup core post : Prog 34) (A B : ℕ) : Prop where
  lf_setup : setup.LoopFree
  cf_setup : setup.CoinFree
  wf_setup : setup.WF
  ng_core : core.NoGrow
  wf_core : core.WF
  tbC_core : tbC core ≤ 4000
  tbD_core : tbD core ≤ 4
  lf_post : post.LoopFree
  cf_post : post.CoinFree
  wf_post : post.WF
  pc_pre : 3 * t + 1 + pcount setup ≤ A
  pc_post : pcount post ≤ B

theorem coinFree_of_noGrow : ∀ {p : Prog k}, p.NoGrow → p.CoinFree
  | .prim _, _ => rfl
  | .coin _, h => absurd h (by simp [NoGrow, noGrowB])
  | .seq p q, h | .ifBlank _ p q, h | .ifBit _ p q, h => by
    simp only [NoGrow, noGrowB, Bool.and_eq_true] at h
    have h1 := coinFree_of_noGrow (p := p) h.1
    have h2 := coinFree_of_noGrow (p := q) h.2
    simp only [Prog.CoinFree, Prog.coinFreeB, Bool.and_eq_true] at h1 h2 ⊢
    exact ⟨h1, h2⟩
  | .loop _ b, h => by
    have := coinFree_of_noGrow (p := b) h
    simpa [Prog.CoinFree, Prog.coinFreeB] using this

theorem timeBound_le_mprog {t : ℕ} {setup core post : Prog 34} {A B : ℕ}
    (h : Shape t setup core post A B) (n : ℕ) :
    timeBound (mprog t setup core post) n ≤
        A * (2 * (n + A) + 5) + 4000 * (n + A + 1) ^ 4 + B * (2 * (n + A + B) + 5) ∧
      lenBound (mprog t setup core post) n ≤ n + A + B := by
  have hlf : (coinsP 2 11 t ⨾ setup).LoopFree := ⟨lf_coinsP _ _ t, h.lf_setup⟩
  have hpc : pcount (coinsP (2 : Fin 34) 11 t ⨾ setup) ≤ A := by
    simp only [pcount, pcount_coinsP]; exact h.pc_pre
  have t1 := timeBound_le_pcount _ hlf n
  have l1 := lenBound_le_pcount _ hlf n
  set L1 := lenBound (coinsP (2 : Fin 34) 11 t ⨾ setup) n
  have t2 := timeBound_le core h.ng_core L1
  have l2 := lenBound_eq core h.ng_core L1
  have t3 := timeBound_le_pcount post h.lf_post L1
  have l3 := lenBound_le_pcount post h.lf_post L1
  have hL1 : L1 ≤ n + A := by omega
  have hpost := h.pc_post
  have e1 : timeBound (mprog t setup core post) n =
      timeBound (coinsP 2 11 t ⨾ setup) n + (timeBound core L1 + timeBound post (lenBound core L1)) :=
    rfl
  have e2 : lenBound (mprog t setup core post) n = lenBound post (lenBound core L1) := rfl
  rw [l2] at e1 e2
  refine ⟨?_, by omega⟩
  rw [e1]
  have a1 : pcount (coinsP (2 : Fin 34) 11 t ⨾ setup) * (2 * (n + pcount (coinsP (2 : Fin 34) 11 t ⨾ setup)) + 5)
      ≤ A * (2 * (n + A) + 5) := Nat.mul_le_mul hpc (by omega)
  have a2 : tbC core * (L1 + 1) ^ tbD core ≤ 4000 * (n + A + 1) ^ 4 :=
    Nat.mul_le_mul h.tbC_core ((Nat.pow_le_pow_left (by omega) _).trans
      (Nat.pow_le_pow_right (by omega) h.tbD_core))
  have a3 : pcount post * (2 * (L1 + pcount post) + 5) ≤ B * (2 * (n + A + B) + 5) :=
    Nat.mul_le_mul hpost (by omega)
  omega

/-- **The output law of the machines**: the `t` coins `u` are drawn onto tape `2`, then the
program is deterministic. -/
theorem run_mach {t : ℕ} {setup core post : Prog 34} {A B : ℕ} (h : Shape t setup core post A B)
    {n : ℕ} (x : List Bool) (hx : x.length ≤ n) :
    (mach t setup core post n A B).run x = (BitString.uniformList t).map fun u =>
      run post (run core (run setup (Function.update (inputStore 0 x) 2 u))) 1 := by
  have hwf : (XProg.prog (mprog t setup core post)).WF :=
    ⟨⟨wf_coinsP _ _ t, h.wf_setup⟩, h.wf_core, h.wf_post⟩
  have hT : XProg.totalTimeT (.prog (mprog t setup core post)) 0 1 n ≤ clockOf n A B := by
    refine (Kit.totalTimeT_le (Kit.xubp_prog (ubp_global _ n)) 0 1).trans ?_
    obtain ⟨h1, h2⟩ := timeBound_le_mprog h n
    unfold clockOf
    omega
  rw [mach, Kit.run_machineC _ hwf 0 1 hT x hx]
  change (Prog.law (mprog t setup core post) (inputStore 0 x)).map _ = _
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

theorem cost_mach (t : ℕ) (setup core post : Prog 34) (n A B : ℕ) :
    (mach t setup core post n A B).cost = clockOf n A B +
      6 * ((mprog t setup core post).size + 4) * 3 ^ 34 * 3 ^ 0 *
        Machine.entryBits 34 ((mprog t setup core post).size + 4) 0 :=
  Kit.cost_machineC _ 0 1 _

/-! ### The arithmetic placed on the 34 tapes

Tapes: `0` input, `1` output, `2` coins `R`, `3` `q`, `4` the constant `1`, `5` `p`, `6` `g`,
`7` an exponent `E`, `8` and `9` results, `10` a base `X`; `11 … 33` scratch. -/

/-- The scratch tapes `11 … 33` are blank. -/
def Blank11 (t : Store 34) : Prop := ∀ i : Fin 34, 11 ≤ i.val → t i = []

theorem Blank11.update {t : Store 34} (h : Blank11 t) {j : Fin 34} (hj : j.val < 11) (v : List Bool) :
    Blank11 (Function.update t j v) := fun i hi => by
  rw [Function.update_of_ne (by rintro rfl; omega)]; exact h i hi

/-- The reduction of the coins mod `q`: `7 := (1 · R) mod q`. -/
def uRed : Fin 20 → Fin 34 :=
  ![7, 4, 2, 3, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26]
/-- `8 := (1 · g^E) mod p`. -/
def uPowG : Fin 28 → Fin 34 :=
  ![8, 6, 7, 5, 4, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30,
    31, 32, 33]
/-- `9 := (1 · X^E) mod p`. -/
def uPowX : Fin 28 → Fin 34 :=
  ![9, 10, 7, 5, 4, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30,
    31, 32, 33]

theorem uRed_inj : Function.Injective uRed := by decide
theorem uPowG_inj : Function.Injective uPowG := by decide
theorem uPowX_inj : Function.Injective uPowX := by decide
theorem uRed_sc : ∀ i : Fin 20, 4 ≤ i.val → 11 ≤ (uRed i).val := by decide
theorem uPowG_sc : ∀ i : Fin 28, 5 ≤ i.val → 11 ≤ (uPowG i).val := by decide
theorem uPowX_sc : ∀ i : Fin 28, 5 ≤ i.val → 11 ≤ (uPowX i).val := by decide

theorem run_red (t : Store 34) (hB : Blank11 t) (hx : (t 4).length = (t 3).length) (hW : t 3 ≠ [])
    (hxv : val (t 4) < val (t 3)) (hm : 2 * val (t 3) ≤ 2 ^ (t 3).length) :
    run (map uRed ModArith.mulModP) t = Function.update t 7 (ModArith.mulModW (t 3) (t 4) (t 2)) :=
  ModArith.run_map_mulModP uRed_inj t (fun i hi => hB _ (uRed_sc i hi)) hx hW hxv hm

theorem run_powG (t : Store 34) (hB : Blank11 t) (hb : (t 6).length = (t 5).length)
    (hc : (t 4).length = (t 5).length) (hW : t 5 ≠ []) (hbv : val (t 6) < val (t 5))
    (hcv : val (t 4) < val (t 5)) (hm : 2 * val (t 5) ≤ 2 ^ (t 5).length) :
    run (map uPowG ModArith.powModP) t =
      Function.update t 8 (ModArith.powModW (t 5) (t 4) (t 6) (t 7)) :=
  ModArith.run_map_powModP uPowG_inj t (fun i hi => hB _ (uPowG_sc i hi)) hb hc hW hbv hcv hm

theorem run_powX (t : Store 34) (hB : Blank11 t) (hb : (t 10).length = (t 5).length)
    (hc : (t 4).length = (t 5).length) (hW : t 5 ≠ []) (hbv : val (t 10) < val (t 5))
    (hcv : val (t 4) < val (t 5)) (hm : 2 * val (t 5) ≤ 2 ^ (t 5).length) :
    run (map uPowX ModArith.powModP) t =
      Function.update t 9 (ModArith.powModW (t 5) (t 4) (t 10) (t 7)) :=
  ModArith.run_map_powModP uPowX_inj t (fun i hi => hB _ (uPowX_sc i hi)) hb hc hW hbv hcv hm

theorem tbC_map {n : ℕ} (u : Fin n → Fin k) (p : Prog n) : tbC (map u p) = tbC p := Prog.tbC_map u p
theorem tbD_map {n : ℕ} (u : Fin n → Fin k) (p : Prog n) : tbD (map u p) = tbD p := Prog.tbD_map u p

/-! ### Output -/

/-- Frame `w` bits of tape `a` onto tape `1`. -/
def outP (a : Fin 34) (w : ℕ) : Prog 34 := NumberKit.frameMoveN 1 a w ⨾ NumberKit.emitW 1 [false]

theorem run_outP {a : Fin 34} (ha : a ≠ 1) (w : ℕ) (t : Store 34) (hw : w ≤ (t a).length) :
    run (outP a w) t = Function.update (Function.update t 1 (t 1 ++ MultiTapeTM.frame ((t a).take w)))
      a ((t a).drop w) := by
  rw [outP, run_seq, NumberKit.run_frameMoveN ha.symm w t hw, NumberKit.run_emitW]
  funext i
  by_cases hi : i = 1
  · subst hi; simp [ha.symm, NumberKit.frame_eq]
  · by_cases hia : i = a
    · subst hia; simp [hi]
    · simp [hi, hia]

theorem lf_outP (a : Fin 34) (w : ℕ) : (outP a w).LoopFree :=
  ⟨lf_frameMoveN _ _ _, lf_emitW _ _⟩
theorem cf_outP (a : Fin 34) (w : ℕ) : (outP a w).CoinFree := by
  have h1 := NumberKit.coinFree_frameMoveN (1 : Fin 34) a w
  have h2 := NumberKit.coinFree_emitW (1 : Fin 34) [false]
  simp only [outP, Prog.CoinFree, Prog.coinFreeB, Bool.and_eq_true] at *
  exact ⟨h1, h2⟩
theorem wf_outP (a : Fin 34) (w : ℕ) : (outP a w).WF :=
  ⟨NumberKit.wf_frameMoveN _ _ _, NumberKit.wf_emitW _ _⟩
theorem pcount_outP (a : Fin 34) (w : ℕ) : pcount (outP a w) = 3 * w + 3 := by
  simp only [outP, pcount, pcount_frameMoveN, pcount_emitW, List.length_singleton]

/-! ### Cost of the machines -/

theorem time_mach (t : ℕ) (setup core post : Prog 34) (n A B : ℕ) :
    (mach t setup core post n A B).time = clockOf n A B := rfl

theorem descLen_mach (t : ℕ) (setup core post : Prog 34) (n A B : ℕ) :
    (mach t setup core post n A B).descLen =
      6 * ((mprog t setup core post).size + 4) * 3 ^ 34 * 3 ^ 0 *
        Machine.entryBits 34 ((mprog t setup core post).size + 4) 0 := by
  have h := cost_mach t setup core post n A B
  rw [Machine.cost, time_mach] at h
  omega

theorem size_mprog_le {t : ℕ} {setup core post : Prog 34} {A B : ℕ}
    (h : Shape t setup core post A B) (hcs : core.size ≤ 43934) :
    (mprog t setup core post).size ≤ 60 * A + 60 * B + 43934 := by
  have h1 := size_le_of_loopFree (p := coinsP (2 : Fin 34) 11 t ⨾ setup) ⟨lf_coinsP _ _ t, h.lf_setup⟩
  have h2 := size_le_of_loopFree h.lf_post
  have h3 : pcount (coinsP (2 : Fin 34) 11 t ⨾ setup) ≤ A := by
    simp only [pcount, pcount_coinsP]; exact h.pc_pre
  have h4 := h.pc_post
  have e : (mprog t setup core post).size =
      (coinsP (2 : Fin 34) 11 t ⨾ setup).size + (core.size + post.size) := rfl
  rw [e]
  omega

/-- The clock is at most `4018 Y^4` once `n + A + B + 1 ≤ Y`. -/
theorem clockOf_le {n A B Y : ℕ} (h : n + A + B + 1 ≤ Y) : clockOf n A B ≤ 4018 * Y ^ 4 := by
  have hY : 1 ≤ Y := by omega
  have a1 : A * (2 * (n + A) + 5) ≤ Y * (7 * Y) := Nat.mul_le_mul (by omega) (by omega)
  have a2 : (n + A + 1) ^ 4 ≤ Y ^ 4 := Nat.pow_le_pow_left (by omega) 4
  have a3 : B * (2 * (n + A + B) + 5) ≤ Y * (7 * Y) := Nat.mul_le_mul (by omega) (by omega)
  have b1 : Y ≤ Y ^ 4 := Nat.le_self_pow (by norm_num) Y
  have b2 : Y * Y ≤ Y ^ 4 := by
    rw [show Y ^ 4 = (Y * Y) * (Y * Y) by ring]; exact Nat.le_mul_of_pos_right _ (by positivity)
  unfold clockOf
  have : Y * (7 * Y) = 7 * (Y * Y) := by ring
  omega

/-- The description length is at most `846 · 3^34 · Z²` once the size plus `4` is at most `Z`. -/
theorem descLen_le {S Z : ℕ} (h : S + 4 ≤ Z) :
    6 * (S + 4) * 3 ^ 34 * 3 ^ 0 * Machine.entryBits 34 (S + 4) 0 ≤ 846 * 3 ^ 34 * Z ^ 2 := by
  have hs : Nat.size (S + 4) ≤ S + 4 := Nat.size_le.mpr Nat.lt_two_pow_self
  have he : Machine.entryBits 34 (S + 4) 0 ≤ 141 * Z := by
    unfold Machine.entryBits; simp only [Nat.size_zero]; omega
  calc 6 * (S + 4) * 3 ^ 34 * 3 ^ 0 * Machine.entryBits 34 (S + 4) 0
      ≤ 6 * Z * 3 ^ 34 * 1 * (141 * Z) := by gcongr; simp
    _ = 846 * 3 ^ 34 * Z ^ 2 := by ring

/-! ### Arithmetic facts -/

theorem bitsLE_eq_toBits (w n : ℕ) : DLog.bitsLE w n = toBits w n := by
  rw [DLog.bitsLE, List.ofFn_eq_map, testBit_eq_toBits]

theorem val_append_false (u : List Bool) : val (u ++ [false]) = val u := by
  induction u with
  | nil => rfl
  | cons b u ih => simp [ih]

/-- **The Diffie–Hellman key**: `(g^a mod p)^b mod p = g^(ab mod q) mod p` when `g^q ≡ 1`. -/
theorem dh_key {g p q : ℕ} (hg : g ^ q % p = 1) (a b : ℕ) :
    (g ^ a % p) ^ b % p = g ^ (a * b % q) % p := by
  rw [← Nat.pow_mod, ← pow_mul]
  conv_lhs => rw [← Nat.div_add_mod (a * b) q, pow_add, pow_mul]
  rw [Nat.mul_mod, Nat.pow_mod, hg, one_pow]
  rcases Nat.lt_or_ge p 2 with hp | hp
  · interval_cases p <;> simp_all [Nat.mod_one]
  · rw [Nat.one_mod_eq_one.mpr (by omega), one_mul, Nat.mod_mod]

/-! ### The Diffie–Hellman machines -/

namespace DHImpl

open NumberKit

variable (P : DLog.ZpParams) (p : KeyExchange.Params) (t : ℕ)

/-- The registers are one bit wider than the elements: `W = w + 1`, so `2p < 2^W`. -/
def W : ℕ := P.width + 1
/-- The word of `q`. -/
def Qw : List Bool := toBits (W P) P.q
/-- The word of `1`. -/
def ONEw : List Bool := toBits (W P) 1
/-- The word of `p`. -/
def Mw : List Bool := toBits (W P) P.p
/-- The word of `g mod p`. -/
def Gw : List Bool := toBits (W P) (P.g % P.p)
/-- The length of the frame of the parameters. -/
def Fw : ℕ := (DH.prefixWord p).length

/-- Alice's state: the `w` low bits of `α`. -/
def st (α : ℕ) : List Bool := DLog.bitsLE P.width α

/-- Write the constants `q`, `1`, `p`, `g` on tapes `3 … 6`. -/
def setupC : Prog 34 := emitW 3 (Qw P) ⨾ emitW 4 (ONEw P) ⨾ emitW 5 (Mw P) ⨾ emitW 6 (Gw P)
/-- Bob's setup: the constants, then `X := m₁ 0` (read from the input). -/
def setupB : Prog 34 :=
  setupC P ⨾ NumberKit.dropN 0 (Fw p) ⨾ unframeN 10 0 P.width ⨾ emitW 10 [false]
/-- Alice's second setup: the constants, then `E := st`, `X := m₂ 0`. -/
def setupA2 : Prog 34 :=
  setupC P ⨾ NumberKit.dropN 0 (Fw p) ⨾ unframeN 7 0 P.width ⨾ unframeN 10 0 P.width ⨾
    emitW 10 [false]

/-- `E := R mod q`, `8 := g^E mod p`. -/
def coreA1 : Prog 34 := map uRed ModArith.mulModP ⨾ map uPowG ModArith.powModP
/-- `E := R mod q`, `8 := g^E mod p`, `9 := X^E mod p`. -/
def coreB : Prog 34 :=
  map uRed ModArith.mulModP ⨾ map uPowG ModArith.powModP ⨾ map uPowX ModArith.powModP
/-- `9 := X^E mod p`. -/
def coreA2 : Prog 34 := map uPowX ModArith.powModP

/-- Output `(g^α, st α)`. -/
def postA1 : Prog 34 := outP 8 P.width ⨾ outP 7 P.width
/-- Output `(g^β, m₁^β)`. -/
def postB : Prog 34 := outP 8 P.width ⨾ outP 9 P.width
/-- Output `m₂^α`. -/
def postA2 : Prog 34 := outP 9 P.width

/-- A bound on the input lengths: `|frame pw| + 4w + 2`. -/
def nIn : ℕ := Fw p + 4 * P.width + 2
/-- A bound on the primitives of the coins and the setups. -/
def Abd : ℕ := 3 * t + Fw p + 10 * P.width + 20
/-- A bound on the primitives of the outputs. -/
def Bbd : ℕ := 6 * P.width + 6

/-- `A₁`: draw `t` coins `R`, `α := R mod q`, output `(g^α mod p, st α)`. -/
noncomputable def alice1M : Machine :=
  mach t (setupC P) coreA1 (postA1 P) (nIn P p) (Abd P p t) (Bbd P)
/-- `B`: draw `t` coins `R`, `β := R mod q`, output `(g^β mod p, m₁^β mod p)`. -/
noncomputable def bobM : Machine :=
  mach t (setupB P p) coreB (postB P) (nIn P p) (Abd P p t) (Bbd P)
/-- `A₂`: output `m₂^α mod p`, `α` read from `st`. -/
noncomputable def alice2M : Machine :=
  mach 0 (setupA2 P p) coreA2 (postA2 P) (nIn P p) (Abd P p t) (Bbd P)

/-! #### The shapes -/

theorem pcount_setupC : pcount (setupC P) = 4 * P.width + 8 := by
  simp only [setupC, pcount, pcount_emitW, Qw, ONEw, Mw, Gw, W, length_toBits]; ring

theorem lf_setupC : (setupC P).LoopFree := ⟨lf_emitW _ _, lf_emitW _ _, lf_emitW _ _, lf_emitW _ _⟩
theorem wf_setupC : (setupC P).WF := ⟨wf_emitW _ _, wf_emitW _ _, wf_emitW _ _, wf_emitW _ _⟩
theorem cf_setupC : (setupC P).CoinFree := by
  have := coinFree_emitW (3 : Fin 34) (Qw P)
  have := coinFree_emitW (4 : Fin 34) (ONEw P)
  have := coinFree_emitW (5 : Fin 34) (Mw P)
  have := coinFree_emitW (6 : Fin 34) (Gw P)
  simp only [setupC, Prog.CoinFree, Prog.coinFreeB, Bool.and_eq_true] at *
  exact ⟨by assumption, by assumption, by assumption, by assumption⟩

theorem shape_A1 : Shape t (setupC P) coreA1 (postA1 P) (Abd P p t) (Bbd P) where
  lf_setup := lf_setupC P
  cf_setup := cf_setupC P
  wf_setup := wf_setupC P
  ng_core := rfl
  wf_core := ⟨WF.map uRed_inj ModArith.wf_mulModP, WF.map uPowG_inj ModArith.wf_powModP⟩
  tbC_core := by simp only [coreA1, tbC, Prog.tbC_map, ModArith.tbC_mulModP, ModArith.tbC_powModP]; omega
  tbD_core := by simp only [coreA1, tbD, Prog.tbD_map, ModArith.tbD_mulModP, ModArith.tbD_powModP]; omega
  lf_post := ⟨lf_outP _ _, lf_outP _ _⟩
  cf_post := by
    have := cf_outP 8 P.width; have := cf_outP 7 P.width
    simp only [postA1, Prog.CoinFree, Prog.coinFreeB, Bool.and_eq_true] at *
    exact ⟨by assumption, by assumption⟩
  wf_post := ⟨wf_outP _ _, wf_outP _ _⟩
  pc_pre := by rw [pcount_setupC, Abd]; omega
  pc_post := by simp only [postA1, pcount, pcount_outP, Bbd]; omega

theorem shape_B : Shape t (setupB P p) coreB (postB P) (Abd P p t) (Bbd P) where
  lf_setup := ⟨lf_setupC P, lf_dropN _ _, lf_unframeN _ _ _, lf_emitW _ _⟩
  cf_setup := by
    have := cf_setupC P
    have := coinFree_dropN (0 : Fin 34) (Fw p)
    have := cf_unframeN (10 : Fin 34) 0 P.width
    have := coinFree_emitW (10 : Fin 34) [false]
    simp only [setupB, Prog.CoinFree, Prog.coinFreeB, Bool.and_eq_true] at *
    exact ⟨by assumption, by assumption, by assumption, by assumption⟩
  wf_setup := ⟨wf_setupC P, wf_dropN _ _, wf_unframeN _ _ _, wf_emitW _ _⟩
  ng_core := rfl
  wf_core := ⟨WF.map uRed_inj ModArith.wf_mulModP, WF.map uPowG_inj ModArith.wf_powModP,
    WF.map uPowX_inj ModArith.wf_powModP⟩
  tbC_core := by simp only [coreB, tbC, Prog.tbC_map, ModArith.tbC_mulModP, ModArith.tbC_powModP]; omega
  tbD_core := by simp only [coreB, tbD, Prog.tbD_map, ModArith.tbD_mulModP, ModArith.tbD_powModP]; omega
  lf_post := ⟨lf_outP _ _, lf_outP _ _⟩
  cf_post := by
    have := cf_outP 8 P.width; have := cf_outP 9 P.width
    simp only [postB, Prog.CoinFree, Prog.coinFreeB, Bool.and_eq_true] at *
    exact ⟨by assumption, by assumption⟩
  wf_post := ⟨wf_outP _ _, wf_outP _ _⟩
  pc_pre := by
    simp only [setupB, pcount, pcount_setupC, pcount_dropN, pcount_unframeN, pcount_emitW,
      List.length_singleton, Abd]; omega
  pc_post := by simp only [postB, pcount, pcount_outP, Bbd]; omega

theorem shape_A2 : Shape 0 (setupA2 P p) coreA2 (postA2 P) (Abd P p t) (Bbd P) where
  lf_setup := ⟨lf_setupC P, lf_dropN _ _, lf_unframeN _ _ _, lf_unframeN _ _ _, lf_emitW _ _⟩
  cf_setup := by
    have := cf_setupC P
    have := coinFree_dropN (0 : Fin 34) (Fw p)
    have := cf_unframeN (7 : Fin 34) 0 P.width
    have := cf_unframeN (10 : Fin 34) 0 P.width
    have := coinFree_emitW (10 : Fin 34) [false]
    simp only [setupA2, Prog.CoinFree, Prog.coinFreeB, Bool.and_eq_true] at *
    exact ⟨by assumption, by assumption, by assumption, by assumption, by assumption⟩
  wf_setup := ⟨wf_setupC P, wf_dropN _ _, wf_unframeN _ _ _, wf_unframeN _ _ _, wf_emitW _ _⟩
  ng_core := rfl
  wf_core := WF.map uPowX_inj ModArith.wf_powModP
  tbC_core := by simp only [coreA2, Prog.tbC_map, ModArith.tbC_powModP]; omega
  tbD_core := by simp only [coreA2, Prog.tbD_map, ModArith.tbD_powModP]; omega
  lf_post := lf_outP _ _
  cf_post := cf_outP _ _
  wf_post := wf_outP _ _
  pc_pre := by
    simp only [setupA2, pcount, pcount_setupC, pcount_dropN, pcount_unframeN, pcount_emitW,
      List.length_singleton, Abd]; omega
  pc_post := by simp only [postA2, pcount_outP, Bbd]; omega

/-! #### Runs -/

variable {P}

theorem valid_facts (hv : P.Valid) : 2 ≤ P.p ∧ 2 ≤ P.q ∧ P.q < P.p ∧ P.p < 2 ^ P.width := by
  obtain ⟨hp, hq, hd, -, -⟩ := hv
  have h1 := hp.two_le
  have h2 := hq.two_le
  refine ⟨h1, h2, ?_, Nat.lt_log2_self⟩
  have := Nat.le_of_dvd (by omega) hd
  omega

section Facts

variable (hv : P.Valid)
include hv

theorem p_lt_W : P.p < 2 ^ W P := by
  have := (valid_facts hv).2.2.2
  rw [W, pow_succ]; omega

theorem two_p_le : 2 * P.p ≤ 2 ^ W P := by
  have := (valid_facts hv).2.2.2
  rw [W, pow_succ]; omega

theorem val_Mw : val (Mw P) = P.p := ModArith.toBits_lt_val (p_lt_W hv)
theorem val_Qw : val (Qw P) = P.q := ModArith.toBits_lt_val
  (lt_trans (valid_facts hv).2.2.1 (p_lt_W hv))
theorem val_ONEw : val (ONEw P) = 1 := ModArith.toBits_lt_val
  (lt_of_lt_of_le (by have := (valid_facts hv).1; omega) (p_lt_W hv).le)
theorem val_Gw : val (Gw P) = P.g % P.p := ModArith.toBits_lt_val
  (lt_trans (Nat.mod_lt _ (by have := (valid_facts hv).1; omega)) (p_lt_W hv))

theorem E_eq (u : List Bool) :
    ModArith.mulModW (Qw P) (ONEw P) u = toBits (W P) (val u % P.q) := by
  rw [ModArith.mulModW, Qw, length_toBits, ← Qw, val_Qw hv, val_ONEw hv, one_mul]

theorem val_E (u : List Bool) : val (toBits (W P) (val u % P.q)) = val u % P.q := by
  have := valid_facts hv
  refine ModArith.toBits_lt_val (lt_trans (Nat.mod_lt _ (by omega)) ?_)
  exact lt_trans this.2.2.1 (p_lt_W hv)

theorem powG_eq (e : List Bool) :
    ModArith.powModW (Mw P) (ONEw P) (Gw P) e = toBits (W P) (P.g ^ val e % P.p) := by
  rw [ModArith.powModW, Mw, length_toBits, ← Mw, val_Mw hv, val_ONEw hv, val_Gw hv, one_mul,
    ← Nat.pow_mod]

theorem powX_eq (b e : List Bool) :
    ModArith.powModW (Mw P) (ONEw P) b e = toBits (W P) (val b ^ val e % P.p) := by
  rw [ModArith.powModW, Mw, length_toBits, ← Mw, val_Mw hv, val_ONEw hv, one_mul]

end Facts

theorem elt_eq (α : ℕ) : P.elt α = toBits P.width (P.g ^ α % P.p) := by
  rw [DLog.ZpParams.elt, DLog.powMod_eq, bitsLE_eq_toBits]

theorem take_W (v : ℕ) : (toBits (W P) v).take P.width = toBits P.width v :=
  ModArith.take_toBits _ _ _ (by rw [W]; omega)

theorem blank_input (x : List Bool) : Blank11 (inputStore (0 : Fin 34) x) := fun i hi => by
  rw [inputStore, Function.update_of_ne (by rintro rfl; simp at hi)]

theorem run_setupC (s : Store 34) (h3 : s 3 = []) (h4 : s 4 = []) (h5 : s 5 = [])
    (h6 : s 6 = []) : run (setupC P) s = Function.update (Function.update (Function.update
      (Function.update s 3 (Qw P)) 4 (ONEw P)) 5 (Mw P)) 6 (Gw P) := by
  simp only [setupC, run_seq, run_emitW]
  simp [h3, h4, h5, h6]

theorem length_W (v : ℕ) : (toBits (W P) v).length = W P := length_toBits _ _

@[simp] theorem len_Qw : (Qw P).length = W P := length_toBits _ _
@[simp] theorem len_ONEw : (ONEw P).length = W P := length_toBits _ _
@[simp] theorem len_Mw : (Mw P).length = W P := length_toBits _ _
@[simp] theorem len_Gw : (Gw P).length = W P := length_toBits _ _

theorem ne_nil_W {l : List Bool} (h : l.length = W P) : l ≠ [] := by
  rintro rfl; simp [W] at h

/-- **The output of `A₁`** on any input, after the coins `u`. -/
theorem out_A1 (hv : P.Valid) (x u : List Bool) :
    run (postA1 P) (run coreA1 (run (setupC P) (Function.update (inputStore 0 x) 2 u))) 1 =
      encodeTuple [P.elt (val u % P.q), st P (val u % P.q)] := by
  have hf := valid_facts hv
  rw [run_setupC _ (by simp [inputStore]) (by simp [inputStore]) (by simp [inputStore])
    (by simp [inputStore])]
  set s1 := Function.update (Function.update (Function.update (Function.update
    (Function.update (inputStore (0 : Fin 34) x) 2 u) 3 (Qw P)) 4 (ONEw P)) 5 (Mw P)) 6 (Gw P) with hs1
  have hB1 : Blank11 s1 := (((((blank_input x).update (by decide) _).update (by decide) _).update
    (by decide) _).update (by decide) _).update (by decide) _
  have e2 : s1 2 = u := by simp [hs1]
  have e3 : s1 3 = Qw P := by simp [hs1]
  have e4 : s1 4 = ONEw P := by simp [hs1]
  have e5 : s1 5 = Mw P := by simp [hs1]
  have e6 : s1 6 = Gw P := by simp [hs1]
  rw [coreA1, run_seq, run_red s1 hB1 (by rw [e3, e4, len_Qw, len_ONEw]) (by rw [e3]; exact ne_nil_W len_Qw)
    (by rw [e3, e4, val_Qw hv, val_ONEw hv]; omega)
    (by rw [e3, val_Qw hv, Qw, length_toBits]; have := two_p_le hv; omega), e2, e3, e4, E_eq hv]
  set s2 := Function.update s1 7 (toBits (W P) (val u % P.q)) with hs2
  rw [run_powG s2 (hB1.update (by decide) _) (by simp [hs2, e5, e6])
    (by simp [hs2, e5, e4]) (by simp [hs2, e5]; exact ne_nil_W len_Mw)
    (by simp [hs2, e5, e6, val_Mw hv, val_Gw hv]; exact Nat.mod_lt _ (by omega))
    (by simp [hs2, e5, e4, val_Mw hv, val_ONEw hv]; omega)
    (by simp only [hs2, Function.update_of_ne (show (5 : Fin 34) ≠ 7 by decide), e5, val_Mw hv];
        rw [Mw, length_toBits]; exact two_p_le hv)]
  have f5 : s2 5 = Mw P := by simp [hs2, e5]
  have f4 : s2 4 = ONEw P := by simp [hs2, e4]
  have f6 : s2 6 = Gw P := by simp [hs2, e6]
  have f7 : s2 7 = toBits (W P) (val u % P.q) := by simp [hs2]
  rw [f5, f4, f6, f7, powG_eq hv, val_E hv]
  set s3 := Function.update s2 8 (toBits (W P) (P.g ^ (val u % P.q) % P.p)) with hs3
  rw [postA1, run_seq, run_outP (by decide) _ s3 (by simp [hs3, length_W, W])]
  rw [run_outP (by decide) _ _ (by simp [hs3, hs2, length_W, W])]
  simp [hs3, hs2, hs1, inputStore, take_W, elt_eq, st, bitsLE_eq_toBits, Prog.encodeTuple_cons,
    Prog.encodeTuple_nil]

theorem val_elt (hv : P.Valid) (α : ℕ) : val (P.elt α) = P.g ^ α % P.p := by
  have hf := valid_facts hv
  rw [elt_eq, ModArith.toBits_lt_val (lt_trans (Nat.mod_lt _ (by omega)) hf.2.2.2)]

theorem length_st (α : ℕ) : (st P α).length = P.width := by simp [st, DLog.bitsLE]

theorem val_st (hv : P.Valid) {α : ℕ} (hα : α < P.q) : val (st P α) = α := by
  have hf := valid_facts hv
  rw [st, bitsLE_eq_toBits, ModArith.toBits_lt_val (by omega)]

theorem drop_input (p : KeyExchange.Params) (rest : List (List Bool)) :
    (encodeTuple (KeyExchange.paramsWord p :: rest)).drop (Fw p) = encodeTuple rest := by
  rw [Prog.encodeTuple_cons, Fw, DH.prefixWord, List.drop_left]

/-- Bob's setup: the constants, and `X := m₁ 0`. -/
theorem run_setupB (m : List Bool) (hm : m.length = P.width) (u : List Bool) :
    run (setupB P p) (Function.update (inputStore 0 (encodeTuple [KeyExchange.paramsWord p, m])) 2 u)
      = Function.update (Function.update (Function.update (Function.update (Function.update
        (Function.update (Function.update (inputStore (0 : Fin 34)
          (encodeTuple [KeyExchange.paramsWord p, m])) 2 u) 3 (Qw P)) 4 (ONEw P)) 5 (Mw P)) 6 (Gw P))
          0 []) 10 (m ++ [false]) := by
  rw [setupB, run_seq, run_setupC _ (by simp [inputStore]) (by simp [inputStore])
    (by simp [inputStore]) (by simp [inputStore]), run_seq, NumberKit.run_dropN]
  simp only [Function.update_of_ne (show (0 : Fin 34) ≠ 6 by decide),
    Function.update_of_ne (show (0 : Fin 34) ≠ 5 by decide),
    Function.update_of_ne (show (0 : Fin 34) ≠ 4 by decide),
    Function.update_of_ne (show (0 : Fin 34) ≠ 3 by decide),
    Function.update_of_ne (show (0 : Fin 34) ≠ 2 by decide)]
  rw [show inputStore (0 : Fin 34) (encodeTuple [KeyExchange.paramsWord p, m]) 0 =
    encodeTuple [KeyExchange.paramsWord p, m] by simp [inputStore], drop_input, run_seq, ← hm,
    run_unframeN (by decide) m [] _ (by simp [Prog.encodeTuple_cons, Prog.encodeTuple_nil]),
    NumberKit.run_emitW]
  funext i
  by_cases h10 : i = 10
  · subst h10; simp [inputStore]
  · by_cases h0 : i = 0
    · subst h0; simp
    · simp [h10, h0]

/-- **The output of `B`** on `m₁ = g^α`, after the coins `u`. -/
theorem out_B (hv : P.Valid) (α : ℕ) (u : List Bool) :
    run (postB P) (run coreB (run (setupB P p) (Function.update
      (inputStore 0 (encodeTuple [KeyExchange.paramsWord p, P.elt α])) 2 u))) 1 =
      encodeTuple [P.elt (val u % P.q), P.elt (α * (val u % P.q) % P.q)] := by
  have hf := valid_facts hv
  rw [run_setupB p (P.elt α) (DH.length_elt P α)]
  set s1 := Function.update (Function.update (Function.update (Function.update (Function.update
        (Function.update (Function.update (inputStore (0 : Fin 34)
          (encodeTuple [KeyExchange.paramsWord p, P.elt α])) 2 u) 3 (Qw P)) 4 (ONEw P)) 5 (Mw P))
          6 (Gw P)) 0 []) 10 (P.elt α ++ [false]) with hs1
  have hB1 : Blank11 s1 := (((((((blank_input _).update (by decide) _).update (by decide) _).update
    (by decide) _).update (by decide) _).update (by decide) _).update (by decide) _).update
    (by decide) _
  have e2 : s1 2 = u := by simp [hs1]
  have e3 : s1 3 = Qw P := by simp [hs1]
  have e4 : s1 4 = ONEw P := by simp [hs1]
  have e5 : s1 5 = Mw P := by simp [hs1]
  have e6 : s1 6 = Gw P := by simp [hs1]
  have e10 : s1 10 = P.elt α ++ [false] := by simp [hs1]
  have hX : (P.elt α ++ [false]).length = W P := by simp [DH.length_elt, W]
  have hXv : val (P.elt α ++ [false]) = P.g ^ α % P.p := by rw [val_append_false, val_elt hv]
  rw [coreB, run_seq, run_red s1 hB1 (by rw [e3, e4, len_Qw, len_ONEw])
    (by rw [e3]; exact ne_nil_W len_Qw)
    (by rw [e3, e4, val_Qw hv, val_ONEw hv]; omega)
    (by rw [e3, val_Qw hv, len_Qw]; have := two_p_le hv; omega), e2, e3, e4, E_eq hv]
  set s2 := Function.update s1 7 (toBits (W P) (val u % P.q)) with hs2
  have f4 : s2 4 = ONEw P := by simp [hs2, e4]
  have f5 : s2 5 = Mw P := by simp [hs2, e5]
  have f6 : s2 6 = Gw P := by simp [hs2, e6]
  have f7 : s2 7 = toBits (W P) (val u % P.q) := by simp [hs2]
  have f10 : s2 10 = P.elt α ++ [false] := by simp [hs2, e10]
  rw [run_seq, run_powG s2 (hB1.update (by decide) _) (by rw [f5, f6, len_Mw, len_Gw])
    (by rw [f5, f4, len_Mw, len_ONEw]) (by rw [f5]; exact ne_nil_W len_Mw)
    (by rw [f5, f6, val_Mw hv, val_Gw hv]; exact Nat.mod_lt _ (by omega))
    (by rw [f5, f4, val_Mw hv, val_ONEw hv]; omega)
    (by rw [f5, val_Mw hv, len_Mw]; exact two_p_le hv), f5, f4, f6, f7, powG_eq hv, val_E hv]
  set s3 := Function.update s2 8 (toBits (W P) (P.g ^ (val u % P.q) % P.p)) with hs3
  have g4 : s3 4 = ONEw P := by simp [hs3, f4]
  have g5 : s3 5 = Mw P := by simp [hs3, f5]
  have g7 : s3 7 = toBits (W P) (val u % P.q) := by simp [hs3, f7]
  have g10 : s3 10 = P.elt α ++ [false] := by simp [hs3, f10]
  rw [run_powX s3 ((hB1.update (by decide) _).update (by decide) _) (by rw [g10, g5, hX, len_Mw])
    (by rw [g5, g4, len_Mw, len_ONEw]) (by rw [g5]; exact ne_nil_W len_Mw)
    (by rw [g10, g5, val_Mw hv, hXv]; exact Nat.mod_lt _ (by omega))
    (by rw [g5, g4, val_Mw hv, val_ONEw hv]; omega)
    (by rw [g5, val_Mw hv, len_Mw]; exact two_p_le hv), g5, g4, g10, g7, powX_eq hv, val_E hv,
    hXv, dh_key hv.2.2.2.1]
  set s4 := Function.update s3 9 (toBits (W P) (P.g ^ (α * (val u % P.q) % P.q) % P.p)) with hs4
  rw [postB, run_seq, run_outP (by decide) _ s4 (by simp [hs4, hs3, length_W, W])]
  rw [run_outP (by decide) _ _ (by simp [hs4, length_W, W])]
  simp [hs4, hs3, hs2, hs1, inputStore, take_W, elt_eq, Prog.encodeTuple_cons,
    Prog.encodeTuple_nil]

/-- Alice's second setup: the constants, `E := st`, and `X := m₂ 0`. -/
theorem run_setupA2 (a m : List Bool) (ha : a.length = P.width) (hm : m.length = P.width)
    (u : List Bool) :
    run (setupA2 P p)
      (Function.update (inputStore 0 (encodeTuple [KeyExchange.paramsWord p, a, m])) 2 u)
      = Function.update (Function.update (Function.update (Function.update (Function.update
        (Function.update (Function.update (Function.update (inputStore (0 : Fin 34)
          (encodeTuple [KeyExchange.paramsWord p, a, m])) 2 u) 3 (Qw P)) 4 (ONEw P)) 5 (Mw P))
          6 (Gw P)) 7 a) 0 []) 10 (m ++ [false]) := by
  rw [setupA2, run_seq, run_setupC _ (by simp [inputStore]) (by simp [inputStore])
    (by simp [inputStore]) (by simp [inputStore]), run_seq, NumberKit.run_dropN]
  simp only [Function.update_of_ne (show (0 : Fin 34) ≠ 6 by decide),
    Function.update_of_ne (show (0 : Fin 34) ≠ 5 by decide),
    Function.update_of_ne (show (0 : Fin 34) ≠ 4 by decide),
    Function.update_of_ne (show (0 : Fin 34) ≠ 3 by decide),
    Function.update_of_ne (show (0 : Fin 34) ≠ 2 by decide)]
  rw [show inputStore (0 : Fin 34) (encodeTuple [KeyExchange.paramsWord p, a, m]) 0 =
    encodeTuple [KeyExchange.paramsWord p, a, m] by simp [inputStore], drop_input, run_seq]
  conv_lhs => rw [show P.width = a.length from ha.symm]
  rw [run_unframeN (by decide) a (encodeTuple [m]) _ (by simp [Prog.encodeTuple_cons]),
    run_seq]
  conv_lhs => rw [show a.length = m.length from ha.trans hm.symm]
  rw [run_unframeN (by decide) m [] _ (by simp [Prog.encodeTuple_cons, Prog.encodeTuple_nil]),
    NumberKit.run_emitW]
  funext i
  by_cases h10 : i = 10
  · subst h10; simp [inputStore]
  · by_cases h0 : i = 0
    · subst h0; simp
    · by_cases h7 : i = 7
      · subst h7; simp [inputStore]
      · simp [h10, h0, h7]

/-- **The output of `A₂`** on `(st α, g^β)` with `α < q`. -/
theorem out_A2 (hv : P.Valid) {α : ℕ} (hα : α < P.q) (β : ℕ) (u : List Bool) :
    run (postA2 P) (run coreA2 (run (setupA2 P p) (Function.update
      (inputStore 0 (encodeTuple [KeyExchange.paramsWord p, st P α, P.elt β])) 2 u))) 1 =
      encodeTuple [P.elt (α * β % P.q)] := by
  have hf := valid_facts hv
  rw [run_setupA2 p (st P α) (P.elt β) (length_st α) (DH.length_elt P β)]
  set s1 := Function.update (Function.update (Function.update (Function.update (Function.update
        (Function.update (Function.update (Function.update (inputStore (0 : Fin 34)
          (encodeTuple [KeyExchange.paramsWord p, st P α, P.elt β])) 2 u) 3 (Qw P)) 4 (ONEw P)) 5
          (Mw P)) 6 (Gw P)) 7 (st P α)) 0 []) 10 (P.elt β ++ [false]) with hs1
  have hB1 : Blank11 s1 := ((((((((blank_input _).update (by decide) _).update (by decide) _).update
    (by decide) _).update (by decide) _).update (by decide) _).update (by decide) _).update
    (by decide) _).update (by decide) _
  have e4 : s1 4 = ONEw P := by simp [hs1]
  have e5 : s1 5 = Mw P := by simp [hs1]
  have e7 : s1 7 = st P α := by simp [hs1]
  have e10 : s1 10 = P.elt β ++ [false] := by simp [hs1]
  have hX : (P.elt β ++ [false]).length = W P := by simp [DH.length_elt, W]
  have hXv : val (P.elt β ++ [false]) = P.g ^ β % P.p := by rw [val_append_false, val_elt hv]
  rw [coreA2, run_powX s1 hB1 (by rw [e10, e5, hX, len_Mw])
    (by rw [e5, e4, len_Mw, len_ONEw]) (by rw [e5]; exact ne_nil_W len_Mw)
    (by rw [e10, e5, val_Mw hv, hXv]; exact Nat.mod_lt _ (by omega))
    (by rw [e5, e4, val_Mw hv, val_ONEw hv]; omega)
    (by rw [e5, val_Mw hv, len_Mw]; exact two_p_le hv), e5, e4, e10, e7, powX_eq hv,
    val_st hv hα, hXv, dh_key hv.2.2.2.1, mul_comm β α]
  rw [postA2, run_outP (by decide) _ _ (by simp [length_W, W])]
  simp [hs1, inputStore, take_W, elt_eq, Prog.encodeTuple_cons, Prog.encodeTuple_nil]

/-! #### The implementation and its laws -/

variable (P)

/-- **The Diffie–Hellman implementation**: `A₁`, `B`, `A₂` are `alice1M`, `bobM`, `alice2M`. -/
noncomputable def impl : Impl KeyExchange.sig where
  machine a := if a = KeyExchange.Alg.alice1 then alice1M P p t
    else if a = KeyExchange.Alg.bob then bobM P p t else alice2M P p t
  deterministic a h := by
    exfalso
    revert h
    unfold KeyExchange.sig
    split_ifs <;> simp

variable {P}

theorem out2_of_run {Alg : Type} {sig : Alg → AlgSig} (im : Impl sig) (a : Alg) (pw : List Bool)
    (xs : List (List Bool)) (μ : PMF (List Bool)) (y₁ y₂ : List Bool → List Bool)
    (hlen : (sig a).outputs.length = 2)
    (h : (im.machine a).run (encodeTuple (pw :: xs)) = μ.map fun u => encodeTuple [y₁ u, y₂ u]) :
    out2 im a pw xs = μ.map fun u => (y₁ u, y₂ u) := by
  simp only [out2, Impl.run, h, PMF.map_comp, hlen]
  congr 1
  funext u
  simp only [Function.comp_apply]
  rw [show (2 : ℕ) = [y₁ u, y₂ u].length from rfl, decodeTuple_encodeTuple]
  rfl

theorem out1_of_run {Alg : Type} {sig : Alg → AlgSig} (im : Impl sig) (a : Alg) (pw : List Bool)
    (xs : List (List Bool)) (y : List Bool)
    (hlen : (sig a).outputs.length = 1)
    (h : (im.machine a).run (encodeTuple (pw :: xs)) = PMF.pure (encodeTuple [y])) :
    out1 im a pw xs = PMF.pure y := by
  simp only [out1, Impl.run, h, PMF.pure_map, hlen]
  rw [show (1 : ℕ) = [y].length from rfl, decodeTuple_encodeTuple]
  rfl

theorem Fw_eq : Fw p = 4 * p.secBits + 4 * p.corrBits + 5 := DH.length_prefixWord p

theorem length_input (rest : List (List Bool)) :
    (encodeTuple (KeyExchange.paramsWord p :: rest)).length = Fw p + (encodeTuple rest).length := by
  rw [Prog.encodeTuple_cons, List.length_append, Fw, DH.prefixWord]

/-- The coins read as a number, reduced mod `q`: the sampler `expSampler q t`. -/
theorem map_coins {X : Type} (q : ℕ) (F : ℕ → X) :
    (BitString.uniformList t).map (fun u => F (val u % q)) = (NumberKit.expSampler q t).map F := by
  rw [show (fun u => F (val u % q)) = (fun r => F (r % q)) ∘ val from rfl, ← PMF.map_comp,
    map_val_uniformList, PMF.map_comp, NumberKit.expSampler, PMF.map_comp]
  rfl

theorem mem_support_expSampler {q t α : ℕ} (hq : 0 < q) (h : α ∈ (NumberKit.expSampler q t).support) :
    α < q := by
  rw [NumberKit.expSampler, PMF.support_map] at h
  obtain ⟨r, -, rfl⟩ := h
  exact Nat.mod_lt _ hq

/-- **The implementation has the Diffie–Hellman laws** with the sampler `expSampler q t` and
Alice's state `st`. -/
theorem laws (hv : P.Valid) : DH.Laws P p (impl P p t) (NumberKit.expSampler P.q t) (st P) where
  alice1 := by
    have hf := valid_facts hv
    rw [out2_of_run (impl P p t) KeyExchange.Alg.alice1 _ [] (BitString.uniformList t)
      (fun u => P.elt (val u % P.q)) (fun u => st P (val u % P.q)) rfl ?_]
    · exact map_coins t P.q (fun α => (P.elt α, st P α))
    · show (alice1M P p t).run _ = _
      rw [alice1M, run_mach (shape_A1 P p t) _ (by
        rw [length_input]; simp [Prog.encodeTuple_nil, nIn]; omega)]
      congr 1
      funext u
      exact out_A1 hv _ u
  bob := by
    intro α _
    have hf := valid_facts hv
    rw [out2_of_run (impl P p t) KeyExchange.Alg.bob _ [P.elt α] (BitString.uniformList t)
      (fun u => P.elt (val u % P.q)) (fun u => P.elt (α * (val u % P.q) % P.q)) rfl ?_]
    · exact map_coins t P.q (fun β => (P.elt β, P.elt (α * β % P.q)))
    · show (bobM P p t).run _ = _
      rw [bobM, run_mach (shape_B P p t) _ (by
        rw [length_input]
        simp [Prog.encodeTuple_cons, Prog.encodeTuple_nil, Prog.length_frame, DH.length_elt, nIn]
        omega)]
      congr 1
      funext u
      exact out_B p hv α u
  alice2 := by
    intro α hα β _
    have hf := valid_facts hv
    have hαq := mem_support_expSampler (by omega) hα
    refine out1_of_run (impl P p t) KeyExchange.Alg.alice2 _ [st P α, P.elt β] _ rfl ?_
    show (alice2M P p t).run _ = _
    rw [alice2M, run_mach (shape_A2 P p t) _ (by
      rw [length_input]
      simp [Prog.encodeTuple_cons, Prog.encodeTuple_nil, Prog.length_frame, DH.length_elt,
        length_st, nIn]; omega), BitString.uniformList_zero, PMF.pure_map, out_A2 p hv hαq β]

/-! #### The cost -/

theorem size_coreA1 : coreA1.size ≤ 43934 := by
  simp only [coreA1, Prog.size, Prog.size_map, (ModArith.bounds_mulModP 0).2.2,
    (ModArith.bounds_powModP 0).2.2]; omega
theorem size_coreB : coreB.size ≤ 43934 := by
  simp only [coreB, Prog.size, Prog.size_map, (ModArith.bounds_mulModP 0).2.2,
    (ModArith.bounds_powModP 0).2.2]; omega
theorem size_coreA2 : coreA2.size ≤ 43934 := by
  simp only [coreA2, Prog.size_map, (ModArith.bounds_powModP 0).2.2]; omega

/-- The constant of the cost bound. -/
def costC : ℕ := 3 * 4018 * 40 ^ 4 + 3 * 846 * 3 ^ 34 * 46000 ^ 2

/-- **The cost of the implementation** is at most `costC · (w + t + λ + κ + 1)^4`. -/
theorem cost_le : KeyExchange.cost (impl P p t) ≤
    costC * (P.width + t + p.secBits + p.corrBits + 1) ^ 4 := by
  set X := P.width + t + p.secBits + p.corrBits + 1 with hX
  have hF := Fw_eq p
  have hY : nIn P p + Abd P p t + Bbd P + 1 ≤ 40 * X := by
    simp only [nIn, Abd, Bbd]; omega
  have hZ : 60 * Abd P p t + 60 * Bbd P + 43934 + 4 ≤ 46000 * X := by
    simp only [Abd, Bbd]; omega
  have hc := clockOf_le hY
  have d1 := descLen_le ((Nat.add_le_add_right (size_mprog_le (shape_A1 P p t) size_coreA1) 4).trans hZ)
  have d2 := descLen_le ((Nat.add_le_add_right (size_mprog_le (shape_B P p t) size_coreB) 4).trans hZ)
  have d3 := descLen_le ((Nat.add_le_add_right (size_mprog_le (shape_A2 P p t) size_coreA2) 4).trans hZ)
  have e : KeyExchange.cost (impl P p t) =
      3 * clockOf (nIn P p) (Abd P p t) (Bbd P) +
        ((alice1M P p t).descLen + (bobM P p t).descLen + (alice2M P p t).descLen) := by
    simp only [KeyExchange.cost]
    have h1 : (impl P p t).machine KeyExchange.Alg.alice1 = alice1M P p t := rfl
    have h2 : (impl P p t).machine KeyExchange.Alg.bob = bobM P p t := rfl
    have h3 : (impl P p t).machine KeyExchange.Alg.alice2 = alice2M P p t := rfl
    rw [h1, h2, h3, alice1M, bobM, alice2M, time_mach, time_mach, time_mach]
    ring
  rw [e, alice1M, bobM, alice2M, descLen_mach, descLen_mach, descLen_mach]
  have p1 : (40 * X) ^ 4 = 40 ^ 4 * X ^ 4 := by ring
  have p2 : (46000 * X) ^ 2 ≤ 46000 ^ 2 * X ^ 4 := by
    rw [mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by norm_num))
  have q2 : 846 * 3 ^ 34 * (46000 * X) ^ 2 ≤ 846 * 3 ^ 34 * (46000 ^ 2 * X ^ 4) :=
    Nat.mul_le_mul_left _ p2
  rw [p1] at hc
  unfold costC
  nlinarith

end DHImpl

end Foundations.DHM
