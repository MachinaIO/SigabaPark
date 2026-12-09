import Definitions.Def_Foundations_Schnorr_Machines
import Definitions.Def_Foundations_PRFMAC_Machines
import Definitions.Def_Foundations_Impl_ElGamal

/-!
# Explicit machines for ElGamal encryption (without random oracles)

Boneh–Shoup (v0.6), Section 11.5 (p. 445): `G() := α ←R Z_q, u ← g^α`;
`E(u, m) := β ←R Z_q, v ← g^β, w ← u^β, k ← H(v, w), c ← E_s(k, m), output (v, c)`;
`D(α, (v, c)) := w ← v^α, k ← H(v, w), output D_s(k, c)`. This file builds, over the order-`q`
subgroup of `Z_p^*`, for **any** KDF implementation `h` (`Def_Foundations_KDF`) and **any** cipher
implementation `e` (`Def_Foundations_Cipher`), explicit machines with the laws
`ElGamal.Laws` of `Def_Foundations_Impl_ElGamal` (`ElG.laws`) and a polynomial cost
(`ElG.cost_le`), proving `Foundations.ElGamal.machines_exist` (`machines_exist`).

## The machines

* `G` is Schnorr's `P₁` machine (`Def_Foundations_Schnorr_Machines`): `α := R mod q` from `t`
  coins, output `(g^α, sc α)`; the secret-key encoding is `st = Schnorr.sc P` (`⌊log₂ q⌋ + 1` bits).
* `E = A ⨟ ⟨H⟩ ⨟ K ⨟ ⟨E_s⟩ ⨟ Z_E` and `D = B ⨟ ⟨H⟩ ⨟ K ⨟ ⟨D_s⟩ ⨟ Z_D` (`Machine.andThenLin`), where
  `⟨M⟩ = Carry.onFirst M n` runs the sub-machine on the first frame and carries the rest along
  (`Def_Foundations_Compose`; two sub-machine calls chained as the module doc there describes):
  * `A` (42-tape `machB`, `t` coins): `β := R mod q`, `v := g^β`, `w := u^β` (`ModArith`), output
    `encodeTuple [encodeTuple [pwK, v, w], m, v]` (`out_A`; `u^β = g^{αβ mod q}` by `DHM.dh_key`);
  * `B` (no coins): parse `st α` and the ciphertext `encodeTuple [v, c]` (`rdN`: a frame of unknown
    length), `w := v^α`, output `encodeTuple [encodeTuple [pwK, v, w], c]` (`out_B`);
  * `K` (glue): on `frame w_H ++ frame m ++ T`, `k := dec1 w_H` (`dec1P`), output
    `frame (encodeTuple [pwC, k, m]) ++ T` (`out_K`);
  * `Z_E`: on `frame w_E ++ frame v`, output `encodeTuple [encodeTuple [v, dec1 w_E]]` (`out_ZE`);
    `Z_D`: on `frame w_D`, output `encodeTuple [true :: dec1 w_D]` (`out_ZD`).
* The glue handles words of unknown length with **loop-free unrolled programs** (`frmN`: frame a
  word; `rdN`: read a frame, a done flag stops it; `dec1P`: decode an arbitrary output word as a
  one-variable tuple — parse a frame from a copy, re-frame the result and compare with the word;
  on a mismatch the word encodes no tuple and `dec1` is `[]`, `run_dec1P`), unrolled `Nb` times,
  `Nb` linear in the parameters' lengths and the clocks of `h` and `e` (output words of a machine
  are at most its clock long, `length_le_time_of_mem`).
* `D` is deterministic (`deterministic_decM`): its stages draw no coins and the sub-machines are
  `h`'s `F` and `e`'s `D_s`, both deterministic. On honest ciphertexts the recomputed KDF key is the
  encryption's key because a deterministic machine outputs a point mass (`run_pure_of_det`).

## Cost

Each 42-tape stage costs at most `KM · X^4` (`machCost`: primitive counts and input bounds at most
`10000 X`), each sub-machine call `Carry.onFirst M n` at most `15923000 · X²` (`onFirstCost`:
`cost ≤ (4n + 15921400) · cost M` with `cost M ≤ X`), and `andThenLin` multiplies costs
(`cost ≤ 500000 · cost₁ · cost₂`), so `E` and `D` cost at most `KE · X^16` (`chainCost`) with
`X = ElGamal.sizeX`. The two sequential calls give a product `cost(h) · cost(e)` (and squares of
the glue), which is still a polynomial in `X` since `X` contains both costs; the statement's form
`C · X^d` is met with `d = 16`, `C = costC = KM + 2 KE`. The constants are not optimized.
-/

set_option linter.unusedSimpArgs false

namespace Foundations.ElGamalM

open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo Cslib Turing
open SigabaNeo.Tape.Prog
open scoped ENNReal

variable {k : ℕ}

/-! ### Loop-free word programs of unknown length -/

/-- A program leaves tape `i` alone if it never writes it (loop-free programs). -/
theorem run_of_preserves {i : Fin k} : ∀ (p : Prog k), p.LoopFree → p.Preserves i →
    ∀ s, run p s i = s i
  | .prim a, _, hp, s => by rw [run_prim]; exact a.apply_of_not_mem s hp
  | .coin j, _, hp, s => by
      have : i ≠ j := fun h => hp h.symm
      simp [Prog.run, Function.update_of_ne this]
  | .seq p q, hl, hp, s => by
      rw [run_seq, run_of_preserves q hl.2 hp.2, run_of_preserves p hl.1 hp.1]
  | .ifBlank j p q, hl, hp, s => by
      rw [run_ifBlank]; split_ifs
      · exact run_of_preserves p hl.1 hp.1 s
      · exact run_of_preserves q hl.2 hp.2 s
  | .ifBit j p q, hl, hp, s => by
      rw [run_ifBit]; split_ifs
      · exact run_of_preserves p hl.1 hp.1 s
      · exact run_of_preserves q hl.2 hp.2 s
  | .loop _ _, hl, _, _ => hl.elim


/-! #### Framing a word of unknown length -/

/-- One step of `frmLoop`: move one bit `b` of `a` to `o` as `true, b` (nothing if `a` is blank). -/
def frmStep (o a : Fin k) : Prog k :=
  .ifBlank a (Prog.nop o)
    (.seq (.prim (.snoc o true)) (.seq (.prim (.snocHead o a)) (.prim (.tail a))))

/-- `n` steps of `frmStep`. -/
def frmLoop (o a : Fin k) : ℕ → Prog k
  | 0 => Prog.nop o
  | n + 1 => .seq (frmStep o a) (frmLoop o a n)

/-- **Frame the word of `a`** (at most `n` bits) onto the end of `o`; `a` is consumed. -/
def frmN (o a : Fin k) (n : ℕ) : Prog k := .seq (frmLoop o a n) (.prim (.snoc o false))

theorem run_frmLoop {o a : Fin k} (hoa : o ≠ a) : ∀ (n : ℕ) (s : Store k), (s a).length ≤ n →
    run (frmLoop o a n) s =
      Function.update (Function.update s o (s o ++ NumberKit.frameBody (s a))) a []
  | 0, s, h => by
    have h0 : s a = [] := List.length_eq_zero_iff.mp (by omega)
    funext i
    by_cases hi : i = a
    · subst hi; simp [frmLoop, h0]
    · by_cases ho : i = o
      · subst ho; simp [frmLoop, h0, NumberKit.frameBody, hi]
      · simp [frmLoop, hi, ho]
  | n + 1, s, h => by
    rw [frmLoop, run_seq, frmStep, run_ifBlank]
    cases hs : s a with
    | nil =>
      rw [if_pos rfl, run_nop, run_frmLoop hoa n s (by rw [hs]; simp), hs]
    | cons b r =>
      rw [if_neg (by simp), run_seq, run_seq, run_prim, run_prim, run_prim]
      rw [hs] at h
      rw [run_frmLoop hoa n _ (by simp [Prim.apply, hoa.symm, hs] at h ⊢; omega)]
      funext i
      by_cases hi : i = a
      · subst hi; simp [Prim.apply]
      · by_cases ho : i = o
        · subst ho; simp [Prim.apply, hoa, hoa.symm, hs, NumberKit.frameBody, hi]
        · simp [Prim.apply, hi, ho]

theorem run_frmN {o a : Fin k} (hoa : o ≠ a) (n : ℕ) (s : Store k) (h : (s a).length ≤ n) :
    run (frmN o a n) s =
      Function.update (Function.update s o (s o ++ MultiTapeTM.frame (s a))) a [] := by
  rw [frmN, run_seq, run_frmLoop hoa n s h, run_prim]
  funext i
  by_cases hi : i = o
  · subst hi; simp [Prim.apply, hoa, NumberKit.frame_eq]
  · by_cases ha : i = a
    · subst ha; simp [Prim.apply, hi]
    · simp [Prim.apply, hi, ha]

/-! #### Reading a frame of unknown length -/

/-- One step of `rdLoop`: unless the flag `d` is raised, read one data bit of the frame on `x`
onto `o`, or consume its end marker and raise `d`. -/
def rdStep (o x d : Fin k) : Prog k :=
  .ifBlank d
    (.ifBit x (.seq (.prim (.tail x)) (.seq (.prim (.snocHead o x)) (.prim (.tail x))))
      (.seq (.prim (.tail x)) (.prim (.snoc d true))))
    (Prog.nop o)

/-- `n` steps of `rdStep`. -/
def rdLoop (o x d : Fin k) : ℕ → Prog k
  | 0 => Prog.nop o
  | n + 1 => .seq (rdStep o x d) (rdLoop o x d n)

/-- **Read a frame** (of fewer than `n` data bits) from `x` onto the end of `o`; the flag `d` is
cleared at the end. -/
def rdN (o x d : Fin k) (n : ℕ) : Prog k := .seq (rdLoop o x d n) (.prim (.clear d))

section Rd

variable {o x d : Fin k}

theorem run_rdLoop_done (n : ℕ) : ∀ (s : Store k), s d ≠ [] → run (rdLoop o x d n) s = s := by
  induction n with
  | zero => intro s _; simp [rdLoop]
  | succ n ih =>
    intro s hs
    rw [rdLoop, run_seq, rdStep, run_ifBlank, if_neg hs, run_nop, ih s hs]

theorem run_rdLoop (hox : o ≠ x) (hod : o ≠ d) (hxd : x ≠ d) :
    ∀ (u r : List Bool) (n : ℕ) (s : Store k), s x = MultiTapeTM.frame u ++ r → s d = [] →
      u.length < n →
      run (rdLoop o x d n) s =
        Function.update (Function.update (Function.update s o (s o ++ u)) x r) d [true]
  | [], r, n + 1, s, hx, hd, _ => by
    rw [NumberKit.frame_eq] at hx
    simp only [NumberKit.frameBody, List.flatMap_nil, List.nil_append, List.singleton_append] at hx
    rw [rdLoop, run_seq, rdStep, run_ifBlank, if_pos hd, run_ifBit, hx]
    simp only [hd_cons, Bool.false_eq_true, if_false, run_seq, run_prim]
    rw [run_rdLoop_done n _ (by simp [Prim.apply])]
    funext i
    by_cases hi : i = d
    · subst hi; simp [Prim.apply, hd, Function.update_of_ne hxd.symm]
    · by_cases hx' : i = x
      · subst hx'; simp [Prim.apply, hi, hx]
      · by_cases ho : i = o
        · subst ho; simp [Prim.apply, hi, hx']
        · simp [Prim.apply, hi, hx', ho]
  | b :: u, r, n + 1, s, hx, hd, hn => by
    rw [NumberKit.frame_eq] at hx
    simp only [NumberKit.frameBody, List.flatMap_cons, List.cons_append, List.singleton_append,
      List.nil_append] at hx
    rw [rdLoop, run_seq, rdStep, run_ifBlank, if_pos hd, run_ifBit, hx]
    simp only [hd_cons, if_true, run_seq, run_prim]
    rw [run_rdLoop hox hod hxd u r n _ (by
        simp [Prim.apply, hox.symm, hx, NumberKit.frame_eq, NumberKit.frameBody])
      (by simp [Prim.apply, hod.symm, hxd.symm, hd]) (by simp at hn; omega)]
    funext i
    by_cases hi : i = d
    · subst hi; simp [Prim.apply]
    · by_cases hx' : i = x
      · subst hx'; simp [Prim.apply, hi]
      · by_cases ho : i = o
        · subst ho; simp [Prim.apply, hi, hx', hox, hx]
        · simp [Prim.apply, hi, hx', ho]

/-- `rdLoop` appends at most `n` bits to `o`, whatever the input. -/
theorem rdLoop_append (hox : o ≠ x) (hod : o ≠ d) :
    ∀ (n : ℕ) (s : Store k), ∃ e : List Bool,
      run (rdLoop o x d n) s o = s o ++ e ∧ e.length ≤ n
  | 0, s => ⟨[], by simp [rdLoop], by simp⟩
  | n + 1, s => by
    rw [rdLoop, run_seq]
    set s' := run (rdStep o x d) s
    obtain ⟨e, he, hl⟩ := rdLoop_append hox hod n s'
    have hs' : ∃ e', s' o = s o ++ e' ∧ e'.length ≤ 1 := by
      simp only [s', rdStep, run_ifBlank, run_ifBit, run_seq, run_prim]
      split_ifs
      · exact ⟨(Function.update s x (s x).tail x).take 1, by simp [Prim.apply, hox], by simp⟩
      · exact ⟨[], by simp [Prim.apply, hod, hox], by simp⟩
      · exact ⟨[], by simp, by simp⟩
    obtain ⟨e', he', hl'⟩ := hs'
    exact ⟨e' ++ e, by rw [he, he', List.append_assoc], by simp; omega⟩

theorem run_rdN (hox : o ≠ x) (hod : o ≠ d) (hxd : x ≠ d) (u r : List Bool) (n : ℕ) (s : Store k)
    (hx : s x = MultiTapeTM.frame u ++ r) (hd : s d = []) (hn : u.length < n) :
    run (rdN o x d n) s = Function.update (Function.update s o (s o ++ u)) x r := by
  rw [rdN, run_seq, run_rdLoop hox hod hxd u r n s hx hd hn, run_prim]
  funext i
  by_cases hi : i = d
  · subst hi; simp [Prim.apply, hd, hod.symm, hxd.symm]
  · simp [Prim.apply, hi]

end Rd

/-! #### Decoding a one-variable output word -/

theorem dec1_frame (u : List Bool) : StreamCipher.dec1 (MultiTapeTM.frame u) = u := by
  rw [← Prog.encodeTuple_single]; exact PRFMAC.dec1_encodeTuple_single u

theorem dec1_of_not_frame (w : List Bool) (h : ∀ u, w ≠ MultiTapeTM.frame u) :
    StreamCipher.dec1 w = [] := by
  unfold StreamCipher.dec1 decodeTuple
  rw [dif_neg]
  · rfl
  · rintro ⟨xs, hl, he⟩
    obtain ⟨u, rfl⟩ := List.length_eq_one_iff.mp hl
    exact h u (by rw [← he, Prog.encodeTuple_single])

theorem length_dec1_le (w : List Bool) : (StreamCipher.dec1 w).length ≤ w.length := by
  by_cases h : ∃ u, w = MultiTapeTM.frame u
  · obtain ⟨u, rfl⟩ := h
    rw [dec1_frame, Prog.length_frame]; omega
  · push_neg at h
    rw [dec1_of_not_frame w h]; simp

/-- **Decode** the word of `a` (at most `n` bits) as a one-variable output: `o := dec1 (s a)`.
Scratch: `c₁, c₂, f, g, d`. Parse a frame from a copy of `a` (whatever the word), re-frame the
result and compare with `a`; on a mismatch clear `o`. -/
def dec1P (a o c₁ c₂ f g d : Fin k) (n : ℕ) : Prog k :=
  .seq (.prim (.copy c₁ a)) <| .seq (rdLoop o c₁ d n) <| .seq (.prim (.copy c₂ o)) <|
    .seq (frmN f c₂ n) <| .seq (.prim (.eq a f g)) (.ifBit g (Prog.nop o) (.prim (.clear o)))

/-- The seven tapes of `dec1P` are distinct. -/
structure Dist7 (a o c₁ c₂ f g d : Fin k) : Prop where
  ao : a ≠ o
  ac1 : a ≠ c₁
  ac2 : a ≠ c₂
  af : a ≠ f
  ag : a ≠ g
  ad : a ≠ d
  oc1 : o ≠ c₁
  oc2 : o ≠ c₂
  of : o ≠ f
  og : o ≠ g
  od : o ≠ d
  c1c2 : c₁ ≠ c₂
  c1f : c₁ ≠ f
  c1g : c₁ ≠ g
  c1d : c₁ ≠ d
  c2f : c₂ ≠ f
  c2g : c₂ ≠ g
  c2d : c₂ ≠ d
  fg : f ≠ g
  fd : f ≠ d
  gd : g ≠ d

theorem rdLoop_preserves {o x d j : Fin k} (hjo : j ≠ o) (hjx : j ≠ x) (hjd : j ≠ d) :
    ∀ n, (rdLoop o x d n).Preserves j
  | 0 => by simp [rdLoop, Prog.nop, Preserves, Prim.writes, hjo]
  | n + 1 => ⟨by simp [rdStep, Prog.nop, Preserves, Prim.writes, hjo, hjx, hjd],
      rdLoop_preserves hjo hjx hjd n⟩

theorem lf_rdLoop (o x d : Fin k) : ∀ n, (rdLoop o x d n).LoopFree
  | 0 => trivial
  | n + 1 => ⟨⟨⟨⟨trivial, trivial, trivial⟩, trivial, trivial⟩, trivial⟩, lf_rdLoop o x d n⟩

theorem run_dec1P {a o c₁ c₂ f g d : Fin k} (h : Dist7 a o c₁ c₂ f g d) (n : ℕ) (s : Store k)
    (ho : s o = []) (hf : s f = []) (hd : s d = []) (hn : (s a).length ≤ n) :
    run (dec1P a o c₁ c₂ f g d n) s o = StreamCipher.dec1 (s a) := by
  set s1 := Function.update s c₁ (s a) with hs1
  set s2 := run (rdLoop o c₁ d n) s1 with hs2
  obtain ⟨e, he, hel⟩ := rdLoop_append (x := c₁) (d := d) h.oc1 h.od n s1
  have e2o : s2 o = e := by rw [hs2, he]; simp [hs1, h.oc1, ho]
  have e2a : s2 a = s a := by
    rw [hs2, run_of_preserves _ (lf_rdLoop _ _ _ n) (rdLoop_preserves h.ao h.ac1 h.ad n)]
    simp [hs1, h.ac1]
  have e2f : s2 f = [] := by
    rw [hs2, run_of_preserves _ (lf_rdLoop _ _ _ n)
      (rdLoop_preserves h.of.symm h.c1f.symm h.fd n)]
    simp [hs1, h.c1f.symm, hf]
  set s3 := Function.update s2 c₂ (s2 o) with hs3
  have e3c : s3 c₂ = e := by simp [hs3, e2o]
  set s4 := Function.update (Function.update s3 f (s3 f ++ MultiTapeTM.frame (s3 c₂))) c₂ []
    with hs4
  have k4 : run (frmN f c₂ n) s3 = s4 := run_frmN h.c2f.symm n s3 (by rw [e3c]; exact hel)
  have e4a : s4 a = s a := by simp [hs4, hs3, h.ac2, h.af, e2a]
  have e4f : s4 f = MultiTapeTM.frame e := by simp [hs4, hs3, h.c2f.symm, h.c2f, e2f, e2o]
  have e4o : s4 o = e := by simp [hs4, hs3, h.oc2, h.of, e2o]
  set s5 := Function.update s4 g [decide (s4 a = s4 f)] with hs5
  have hfin : run (dec1P a o c₁ c₂ f g d n) s o =
      if s a = MultiTapeTM.frame e then e else [] := by
    have k5 : run (dec1P a o c₁ c₂ f g d n) s =
        run (.ifBit g (Prog.nop o) (.prim (.clear o))) s5 := by
      simp only [dec1P, run_seq, run_prim]
      rw [show Prim.apply (.copy c₁ a) s = s1 from rfl, ← hs2,
        show Prim.apply (.copy c₂ o) s2 = s3 from rfl, k4]
      rfl
    rw [k5, run_ifBit]
    have g5 : s5 g = [decide (s a = MultiTapeTM.frame e)] := by simp [hs5, e4a, e4f]
    rw [g5]
    by_cases hc : s a = MultiTapeTM.frame e
    · simp [hc, hs5, h.og, e4o]
    · simp [hc, Prim.apply]
  rw [hfin]
  split_ifs with hc
  · rw [hc, dec1_frame]
  · symm
    apply dec1_of_not_frame
    intro u hu
    apply hc
    have hlu : u.length < n := by
      have := congrArg List.length hu; rw [Prog.length_frame] at this; omega
    have hr := run_rdLoop (o := o) (x := c₁) (d := d) h.oc1 h.od h.c1d u [] n s1
      (by simp [hs1, hu]) (by simp [hs1, h.c1d.symm, hd]) hlu
    have : e = u := by
      have h1 := congrArg (fun t => t o) hr
      rw [← hs2] at h1
      simp only [e2o] at h1
      simpa [h.od, h.oc1, hs1, ho] using h1
    rw [this, hu]


/-! #### Structure: loop-free, coin-free, well-formed, number of primitives, preserved tapes -/

theorem lf_frmLoop (o a : Fin k) : ∀ n, (frmLoop o a n).LoopFree
  | 0 => trivial
  | n + 1 => ⟨⟨trivial, trivial, trivial, trivial⟩, lf_frmLoop o a n⟩

theorem lf_frmN (o a : Fin k) (n : ℕ) : (frmN o a n).LoopFree := ⟨lf_frmLoop o a n, trivial⟩

theorem lf_rdN (o x d : Fin k) (n : ℕ) : (rdN o x d n).LoopFree := ⟨lf_rdLoop o x d n, trivial⟩

theorem lf_dec1P (a o c₁ c₂ f g d : Fin k) (n : ℕ) : (dec1P a o c₁ c₂ f g d n).LoopFree :=
  ⟨trivial, lf_rdLoop _ _ _ n, trivial, lf_frmN _ _ n, trivial, trivial, trivial⟩

theorem cf_frmLoop (o a : Fin k) : ∀ n, (frmLoop o a n).CoinFree
  | 0 => rfl
  | n + 1 => by
    have := cf_frmLoop o a n
    simp only [Prog.CoinFree, frmLoop, frmStep, Prog.nop, Prog.coinFreeB, Bool.and_eq_true] at *
    exact ⟨⟨trivial, trivial, trivial, trivial⟩, this⟩

theorem cf_frmN (o a : Fin k) (n : ℕ) : (frmN o a n).CoinFree := by
  have := cf_frmLoop o a n
  simp only [Prog.CoinFree, frmN, Prog.coinFreeB, Bool.and_eq_true] at *
  exact ⟨this, trivial⟩

theorem cf_rdLoop (o x d : Fin k) : ∀ n, (rdLoop o x d n).CoinFree
  | 0 => rfl
  | n + 1 => by
    have := cf_rdLoop o x d n
    simp only [Prog.CoinFree, rdLoop, rdStep, Prog.nop, Prog.coinFreeB, Bool.and_eq_true,
      Bool.and_self] at *
    exact ⟨trivial, this⟩

theorem cf_rdN (o x d : Fin k) (n : ℕ) : (rdN o x d n).CoinFree := by
  have := cf_rdLoop o x d n
  simp only [Prog.CoinFree, rdN, Prog.coinFreeB, Bool.and_eq_true] at *
  exact ⟨this, trivial⟩

theorem cf_dec1P (a o c₁ c₂ f g d : Fin k) (n : ℕ) : (dec1P a o c₁ c₂ f g d n).CoinFree := by
  have h1 := cf_rdLoop o c₁ d n
  have h2 := cf_frmN f c₂ n
  simp only [Prog.CoinFree, dec1P, Prog.nop, Prog.coinFreeB, Bool.and_eq_true, Bool.and_self]
    at *
  exact ⟨trivial, h1, trivial, h2, trivial⟩

theorem wf_of_lf : ∀ (p : Prog k), p.LoopFree → p.WF
  | .prim _, _ | .coin _, _ => trivial
  | .seq p q, h => ⟨wf_of_lf p h.1, wf_of_lf q h.2⟩
  | .ifBlank _ p q, h => ⟨wf_of_lf p h.1, wf_of_lf q h.2⟩
  | .ifBit _ p q, h => ⟨wf_of_lf p h.1, wf_of_lf q h.2⟩
  | .loop _ _, h => h.elim

theorem pcount_frmLoop (o a : Fin k) : ∀ n, pcount (frmLoop o a n) = 5 * n + 1
  | 0 => rfl
  | n + 1 => by
    simp only [frmLoop, frmStep, Prog.nop, pcount, pcount_frmLoop o a n]; ring

theorem pcount_frmN (o a : Fin k) (n : ℕ) : pcount (frmN o a n) = 5 * n + 2 := by
  simp only [frmN, pcount, pcount_frmLoop]

theorem pcount_rdLoop (o x d : Fin k) : ∀ n, pcount (rdLoop o x d n) = 8 * n + 1
  | 0 => rfl
  | n + 1 => by
    simp only [rdLoop, rdStep, Prog.nop, pcount, pcount_rdLoop o x d n]; ring

theorem pcount_rdN (o x d : Fin k) (n : ℕ) : pcount (rdN o x d n) = 8 * n + 2 := by
  simp only [rdN, pcount, pcount_rdLoop]

theorem pcount_dec1P (a o c₁ c₂ f g d : Fin k) (n : ℕ) :
    pcount (dec1P a o c₁ c₂ f g d n) = 13 * n + 9 := by
  simp only [dec1P, Prog.nop, pcount, pcount_rdLoop, pcount_frmN]; ring

theorem frmLoop_preserves {o a j : Fin k} (hjo : j ≠ o) (hja : j ≠ a) :
    ∀ n, (frmLoop o a n).Preserves j
  | 0 => by simp [frmLoop, Prog.nop, Preserves, Prim.writes, hjo]
  | n + 1 => ⟨by simp [frmStep, Prog.nop, Preserves, Prim.writes, hjo, hja],
      frmLoop_preserves hjo hja n⟩

theorem frmN_preserves {o a j : Fin k} (hjo : j ≠ o) (hja : j ≠ a) (n : ℕ) :
    (frmN o a n).Preserves j :=
  ⟨frmLoop_preserves hjo hja n, by simp [Preserves, Prim.writes, hjo]⟩

theorem rdN_preserves {o x d j : Fin k} (hjo : j ≠ o) (hjx : j ≠ x) (hjd : j ≠ d) (n : ℕ) :
    (rdN o x d n).Preserves j :=
  ⟨rdLoop_preserves hjo hjx hjd n, by simp [Preserves, Prim.writes, hjd]⟩

theorem dec1P_preserves {a o c₁ c₂ f g d j : Fin k} (hjo : j ≠ o) (hj1 : j ≠ c₁) (hj2 : j ≠ c₂)
    (hjf : j ≠ f) (hjg : j ≠ g) (hjd : j ≠ d) (n : ℕ) : (dec1P a o c₁ c₂ f g d n).Preserves j :=
  ⟨by simp [Preserves, Prim.writes, hj1], rdLoop_preserves hjo hj1 hjd n,
    by simp [Preserves, Prim.writes, hj2], frmN_preserves hjf hj2 n,
    by simp [Preserves, Prim.writes, hjg], by simp [Prog.nop, Preserves, Prim.writes, hjo]⟩


/-! ### Facts about machines -/

/-- An output word of a machine is at most its clock long. -/
theorem length_le_time_of_mem (M : Machine) (x w : List Bool) (hw : w ∈ (M.run x).support) :
    w.length ≤ M.time := by
  rw [Machine.run_eq_law, PMF.mem_support_map_iff] at hw
  obtain ⟨c, hc, rfl⟩ := hw
  have := Compose.length_output_of_mem_law M.machine M.time _ c hc
  simpa [MultiTapeMachine.initialConfig] using this

/-- A machine whose transitions ignore the coin runs to a point mass, from every configuration. -/
theorem det_runWith_pure {k : ℕ} {S : Type} {input : List Bool}
    (M : MultiTapePTM k Bool S (Fin 0))
    (hM : ∀ q a w o, M.tr q a w o true = M.tr q a w o false)
    (oracle : Fin 0 × List Bool → StateT Unit PMF (List Bool)) :
    ∀ (n : ℕ) (cfg : MultiTapeMachine.Config k Bool S (Fin 0) input),
      ∃ c', ProbOracleComp.runWith oracle (M.runOracleConfigFrom n cfg) () =
        PMF.pure (c', ()) := by
  intro n
  induction n with
  | zero => intro cfg; exact ⟨cfg, SigabaNeo.law_zero M oracle cfg ()⟩
  | succ n ih =>
    intro cfg
    rcases hq : cfg.tapes.state with _ | q
    · exact ⟨cfg, SigabaNeo.law_halted M oracle _ cfg () hq⟩
    · rw [SigabaNeo.law_succ_live M oracle n cfg () hq]
      have hc : (fun bit => SigabaNeo.stepLaw M oracle n cfg ()
          (M.tr q cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols cfg.answerSymbols bit)) =
          fun _ => SigabaNeo.stepLaw M oracle n cfg ()
            (M.tr q cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols cfg.answerSymbols false) := by
        funext bit
        cases bit
        · rfl
        · rw [hM]
      rw [hc, PMF.bind_const]
      cases M.tr q cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols cfg.answerSymbols false with
      | step action symbol move => exact ih _
      | query op next => exact op.elim0

/-- **A deterministic machine outputs a point mass.** -/
theorem run_pure_of_det (A : Machine) (hdet : A.Deterministic) (x : List Bool) :
    ∃ y, A.run x = PMF.pure y := by
  let O : Fin 0 × List Bool → StateT Unit PMF (List Bool) := fun e => e.1.elim0
  obtain ⟨c, hc⟩ := det_runWith_pure A.machine hdet O A.time (A.machine.initialConfig x)
  refine ⟨c.tapes.output, ?_⟩
  rw [Machine.run_eq_runWith A O x (), Machine.runWith, MultiTapePTM.runOracle_eq_map,
    ProbOracleComp.runWith_map, hc]
  simp

/-- Every length in `msgLens` is at most the length of its encoding. -/
theorem le_length_encFinset {s : Finset ℕ} {n : ℕ} (hn : n ∈ s) : n ≤ (encFinset s).length := by
  rw [encFinset, Glue.length_encodeTuple]
  have hmem : unary n ∈ (s.sort (· ≤ ·)).map unary :=
    List.mem_map.mpr ⟨n, (Finset.mem_sort _).mpr hn, rfl⟩
  have h1 := List.le_sum_of_mem (List.mem_map.mpr ⟨unary n, hmem, rfl⟩ :
    2 * (unary n).length + 1 ∈ ((s.sort (· ≤ ·)).map unary).map fun a => 2 * a.length + 1)
  simp only [unary, List.length_replicate] at h1
  omega

/-- A machine of the bounded-loader shape without coins outputs a point mass. -/
theorem run_machB_zero {setup core post : Prog 42} {A B : ℕ} (h : SchnorrM.Shape 0 setup core post A B)
    (n : ℕ) (x : List Bool) (hx : x.length ≤ n + 1) :
    (SchnorrM.machB 0 setup core post n).run x =
      PMF.pure (run post (run core (run setup (Function.update (inputStore 0 x) 2 []))) 1) := by
  rw [SchnorrM.run_machB h n x, BitString.uniformList_zero, PMF.pure_map, List.take_of_length_le hx]

/-! ### The arithmetic machines -/

namespace ElG

open NumberKit SchnorrM SchnorrM.SchnorrImpl DHM

/-- `14 := (1 · [11]^{[10]}) mod p`. -/
def uX : Fin 28 → Fin 42 :=
  ![14, 11, 10, 5, 4, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38,
    39, 40, 41]
/-- `13 := (1 · [11]^{[10]}) mod p`. -/
def uY : Fin 28 → Fin 42 :=
  ![13, 11, 10, 5, 4, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38,
    39, 40, 41]

theorem uX_inj : Function.Injective uX := by decide
theorem uY_inj : Function.Injective uY := by decide
theorem uX_sc : ∀ i : Fin 28, 5 ≤ i.val → 19 ≤ (uX i).val := by decide
theorem uY_sc : ∀ i : Fin 28, 5 ≤ i.val → 19 ≤ (uY i).val := by decide

variable (P : DLog.ZpParams) (p : PKE.Params) (secK secS zLen : ℕ)

/-- The parameters word of the scheme. -/
def pwE : List Bool := PKE.paramsWord p
/-- The parameters word of the KDF. -/
def pwK : List Bool := KDF.paramsWord (ElGamal.kdfParams P secK zLen)
/-- The parameters word of the cipher. -/
def pwC : List Bool := Cipher.paramsWord (ElGamal.cipherParams secS zLen p.msgLens)
/-- The length of the KDF's input `encodeTuple [pwK, v, w]`. -/
def LH : ℕ := 2 * (pwK P secK zLen).length + 1 + 2 * (2 * P.width + 1)

/-! #### `E`, first stage: `β ← R mod q`, `v = g^β`, `w = u^β` -/

/-- `11 := u ++ 0`, input left on tape `0`: `frame m`. -/
def setupA : Prog 42 :=
  setupC P ⨾ dropN 0 (2 * (pwE p).length + 1) ⨾ rd 11 P.width [false]
/-- `10 := R mod q`, `13 := g^{[10]} mod p`, `14 := [11]^{[10]} mod p`. -/
def coreA : Prog 42 :=
  map uZ ModArith.mulModP ⨾ map uS1 ModArith.powModP ⨾ map uX ModArith.powModP
/-- Output `frame (encodeTuple [pwK, v, w]) ++ frame m ++ frame v` (`m` at most `N` bits framed). -/
def postA (N : ℕ) : Prog 42 :=
  .prim (.copy 15 13) ⨾ emitW 20 (MultiTapeTM.frame (pwK P secK zLen)) ⨾ outG 20 13 P.width ⨾
    outG 20 14 P.width ⨾ outG 1 20 (LH P secK zLen) ⨾ moveN 1 0 N ⨾ outG 1 15 P.width

variable {P}

theorem length_elt (α : ℕ) : (P.elt α).length = P.width := by
  rw [DHImpl.elt_eq]; exact length_toBits _ _

theorem val_elt (hv : P.Valid) (α : ℕ) : val (P.elt α) = P.g ^ α % P.p := by
  rw [DHImpl.elt_eq, ModArith.toBits_lt_val]
  exact lt_trans (Nat.mod_lt _ (by have := (DHImpl.valid_facts hv).1; omega))
    (DHImpl.valid_facts hv).2.2.2

theorem setup_A (α : ℕ) (m u : List Bool) :
    let s := run (setupA P p) (Function.update (inputStore 0 (encodeTuple [pwE p, P.elt α, m])) 2 u)
    Blank19 s ∧ Consts P s ∧ s 0 = MultiTapeTM.frame m ∧ s 1 = [] ∧ s 2 = u ∧
      s 11 = P.elt α ++ [false] ∧ s 15 = [] := by
  intro s
  simp only [s, setupA, run_seq]
  have hI := init_setupC P (encodeTuple [pwE p, P.elt α, m]) u
  set s1 := run (setupC P) (Function.update (inputStore 0 (encodeTuple [pwE p, P.elt α, m])) 2 u)
  have b11 := hI.blank 11 (by decide)
  have b15 := hI.blank 15 (by decide)
  rw [run_skip s1 (pwE p) _ (by rw [hI.t0, frame_append]) _ (by rw [Prog.length_frame])]
  rw [run_rd (o := 11) (by decide) _ (P.elt α) (encodeTuple [m]) _ (by simp [frame_append]) _
    (length_elt α)]
  have hB := hI.blank19
  have hCs := hI.consts
  refine ⟨?_, ?_, by simp [Prog.encodeTuple_single], by simp [hI.t1], by simp [hI.t2],
    by simp [b11], by simp [b15]⟩
  · intro j hj
    have : j ≠ 0 := by rintro rfl; simp at hj
    have : j ≠ 11 := by rintro rfl; simp at hj
    simp [*, hB j hj]
  · constructor <;> simp [hCs.h3, hCs.h4, hCs.h5, hCs.h6, hCs.h7, hCs.h8, hCs.h9]


theorem run_postA (N : ℕ) (t : Store 42) (V K M : List Bool) (h13 : t 13 = V) (h14 : t 14 = K)
    (h20 : t 20 = []) (h1 : t 1 = []) (h0 : t 0 = M) (hV : P.width ≤ V.length)
    (hK : P.width ≤ K.length) (hM : M.length ≤ N) :
    run (postA P secK zLen N) t 1 =
      MultiTapeTM.frame (MultiTapeTM.frame (pwK P secK zLen) ++
        MultiTapeTM.frame (V.take P.width) ++ MultiTapeTM.frame (K.take P.width)) ++ M ++
        MultiTapeTM.frame (V.take P.width) := by
  simp only [postA, run_seq, run_prim, Prim.apply]
  rw [run_emitW]
  set C := MultiTapeTM.frame (pwK P secK zLen)
  set t2 := Function.update (Function.update t 15 (t 13)) 20
    (Function.update t 15 (t 13) 20 ++ C) with ht2
  rw [run_outG (o := 20) (a := 13) (by decide) _ t2 (by simp [ht2, h13, hV])]
  set t3 := Function.update (Function.update t2 20 (t2 20 ++ MultiTapeTM.frame ((t2 13).take P.width)))
    13 ((t2 13).drop P.width) with ht3
  rw [run_outG (o := 20) (a := 14) (by decide) _ t3 (by simp [ht3, ht2, h14, hK])]
  set t4 := Function.update (Function.update t3 20 (t3 20 ++ MultiTapeTM.frame ((t3 14).take P.width)))
    14 ((t3 14).drop P.width) with ht4
  have e20 : t4 20 = C ++ MultiTapeTM.frame (V.take P.width) ++ MultiTapeTM.frame (K.take P.width) := by
    simp [ht4, ht3, ht2, h20, h13, h14]
  have e1 : (t4 20).length = LH P secK zLen := by
    rw [e20]; simp [C, LH, Prog.length_frame, hV, hK]; omega
  rw [run_outG (o := 1) (a := 20) (by decide) _ t4 (by rw [e1])]
  set t5 := Function.update (Function.update t4 1 (t4 1 ++ MultiTapeTM.frame ((t4 20).take
    (LH P secK zLen)))) 20 ((t4 20).drop (LH P secK zLen)) with ht5
  rw [run_moveN (o := 1) (x := 0) (by decide) N t5]
  set t6 := Function.update (Function.update t5 1 (t5 1 ++ (t5 0).take N)) 0 ((t5 0).drop N) with ht6
  have e15 : t6 15 = V := by simp [ht6, ht5, ht4, ht3, ht2, h13]
  rw [run_outG (o := 1) (a := 15) (by decide) _ t6 (by rw [e15]; exact hV)]
  have e61 : t6 1 = MultiTapeTM.frame (C ++ MultiTapeTM.frame (V.take P.width) ++
      MultiTapeTM.frame (K.take P.width)) ++ M := by
    rw [ht6]
    simp only [Function.update_of_ne (show (1 : Fin 42) ≠ 0 by decide), Function.update_self]
    have : t5 0 = M := by simp [ht5, ht4, ht3, ht2, h0]
    rw [this, List.take_of_length_le hM, ht5]
    simp only [Function.update_of_ne (show (1 : Fin 42) ≠ 20 by decide), Function.update_self]
    rw [← e1, List.take_length, e20]
    simp [ht4, ht3, ht2, h1]
  simp only [Function.update_of_ne (show (1 : Fin 42) ≠ 15 by decide), Function.update_self]
  rw [e61, e15, List.append_assoc]


theorem pow_val_elt (hv : P.Valid) (α β : ℕ) :
    (P.g ^ α % P.p) ^ β % P.p = P.g ^ (α * β % P.q) % P.p :=
  DHM.dh_key hv.2.2.2.1 α β

/-- **The arithmetic of `E`**: `10 := β = R mod q`, `13 := g^β`, `14 := u^β = g^{αβ mod q}`. -/
theorem run_coreA (hv : P.Valid) (α : ℕ) (s : Store 42) (hB : Blank19 s) (hC : Consts P s)
    (h11 : s 11 = P.elt α ++ [false]) :
    run coreA s = Function.update (Function.update (Function.update s 10
      (toBits (DHImpl.W P) (val (s 2) % P.q))) 13
      (toBits (DHImpl.W P) (P.g ^ (val (s 2) % P.q) % P.p))) 14
      (toBits (DHImpl.W P) (P.g ^ (α * (val (s 2) % P.q) % P.q) % P.p)) := by
  have hf := DHImpl.valid_facts hv
  simp only [coreA, run_seq]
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
  set s2 := Function.update s1 13 (toBits (DHImpl.W P) (P.g ^ (val (s 2) % P.q) % P.p)) with hs2
  have hB2 : Blank19 s2 := hB1.update (by decide) _
  have hC2 : Consts P s2 := hC1.update (by decide) _
  have e11 : s2 11 = P.elt α ++ [false] := by simp [hs2, hs1, h11]
  have e10' : s2 10 = toBits (DHImpl.W P) (val (s 2) % P.q) := by simp [hs2, hs1]
  have hl11 : (P.elt α ++ [false]).length = DHImpl.W P := by
    simp [length_elt, DHImpl.W]
  have hv11 : val (P.elt α ++ [false]) = P.g ^ α % P.p := by
    rw [DHM.val_append_false, val_elt hv]
  rw [run_pow uX_inj uX_sc s2 hB2 P.p (by rw [show uX 3 = 5 from rfl, hC2.h5, DHImpl.val_Mw hv])
    (by rw [show uX 3 = 5 from rfl, hC2.h5]; simp) (DHImpl.two_p_le hv)
    (by rw [show uX 1 = 11 from rfl, e11, hl11]) (by rw [show uX 4 = 4 from rfl, hC2.h4]; simp)
    (by rw [show uX 1 = 11 from rfl, e11, hv11]; exact Nat.mod_lt _ (by omega))
    (by rw [show uX 4 = 4 from rfl, hC2.h4, DHImpl.val_ONEw hv]; omega)]
  simp only [show uX 0 = 14 from rfl, show uX 1 = 11 from rfl, show uX 2 = 10 from rfl,
    show uX 4 = 4 from rfl, hC2.h4, e11, e10', hv11, DHImpl.val_ONEw hv, DHImpl.val_E hv, one_mul,
    pow_val_elt hv]


/-- **The output of `E`'s first stage** after the coins `u`, `β = val u mod q`:
`encodeTuple [encodeTuple [pwK, g^β, g^{αβ}], m, g^β]`. -/
theorem out_A (hv : P.Valid) (α : ℕ) (m u : List Bool) (N : ℕ)
    (hN : (MultiTapeTM.frame m).length ≤ N) :
    run (postA P secK zLen N) (run coreA (run (setupA P p)
      (Function.update (inputStore 0 (encodeTuple [pwE p, P.elt α, m])) 2 u))) 1 =
      encodeTuple [encodeTuple [pwK P secK zLen, P.elt (val u % P.q),
        P.elt (α * (val u % P.q) % P.q)], m, P.elt (val u % P.q)] := by
  obtain ⟨hB, hC, h0, h1, h2, h11, h15⟩ := setup_A p α m u
  set s := run (setupA P p) (Function.update (inputStore 0 (encodeTuple [pwE p, P.elt α, m])) 2 u)
  rw [run_coreA hv α s hB hC h11, h2]
  rw [run_postA secK zLen N _ (toBits (DHImpl.W P) (P.g ^ (val u % P.q) % P.p))
    (toBits (DHImpl.W P) (P.g ^ (α * (val u % P.q) % P.q) % P.p)) (MultiTapeTM.frame m)
    (by simp) (by simp) (by simp [hB 20 (by decide)]) (by simp [h1]) (by simp [h0])
    (by simp [DHImpl.W]) (by simp [DHImpl.W]) hN]
  simp [DHImpl.take_W, DHImpl.elt_eq, Prog.encodeTuple_cons, Prog.encodeTuple_nil]


/-! #### `D`, first stage: `w = v^α` -/

variable (P)

/-- `10 := α ++ 0…`, `15 := frame c`, `11 := v ++ 0` (the ciphertext frame read with `rdN`). -/
def setupB (N : ℕ) : Prog 42 :=
  setupC P ⨾ dropN 0 (2 * (pwE p).length + 1) ⨾ rd 10 (Sw P) (pad P (Sw P)) ⨾ rdN 15 0 16 N ⨾
    unframeN 11 15 P.width ⨾ emitW 11 [false]
/-- `13 := [11]^{[10]} mod p`. -/
def coreB : Prog 42 := map uY ModArith.powModP
/-- Output `frame (encodeTuple [pwK, v, w]) ++ frame c`. -/
def postB (N : ℕ) : Prog 42 :=
  emitW 20 (MultiTapeTM.frame (pwK P secK zLen)) ⨾ outG 20 11 P.width ⨾ outG 20 13 P.width ⨾
    outG 1 20 (LH P secK zLen) ⨾ moveN 1 15 N

variable {P}

theorem setup_B (α β : ℕ) (c u : List Bool) (N : ℕ)
    (hN : (encodeTuple [P.elt β, c]).length < N) :
    let s := run (setupB P p N) (Function.update (inputStore 0
      (encodeTuple [pwE p, Schnorr.sc P α, encodeTuple [P.elt β, c]])) 2 u)
    Blank19 s ∧ Consts P s ∧ s 1 = [] ∧ s 10 = Schnorr.sc P α ++ pad P (Sw P) ∧
      s 11 = P.elt β ++ [false] ∧ s 15 = MultiTapeTM.frame c := by
  intro s
  simp only [s, setupB, run_seq]
  have hI := init_setupC P (encodeTuple [pwE p, Schnorr.sc P α, encodeTuple [P.elt β, c]]) u
  set s1 := run (setupC P) (Function.update (inputStore 0
    (encodeTuple [pwE p, Schnorr.sc P α, encodeTuple [P.elt β, c]])) 2 u)
  have b10 := hI.blank 10 (by decide)
  have b11 := hI.blank 11 (by decide)
  have b15 := hI.blank 15 (by decide)
  have b16 := hI.blank 16 (by decide)
  rw [run_skip s1 (pwE p) _ (by rw [hI.t0, frame_append]) _ (by rw [Prog.length_frame])]
  rw [run_rd (o := 10) (by decide) _ (Schnorr.sc P α) (encodeTuple [encodeTuple [P.elt β, c]]) _
    (by simp [frame_append]) _ (length_sc α)]
  set s2 := Function.update (Function.update (Function.update s1 0 (encodeTuple [Schnorr.sc P α,
    encodeTuple [P.elt β, c]])) 0 (encodeTuple [encodeTuple [P.elt β, c]])) 10
    (Function.update s1 0 (encodeTuple [Schnorr.sc P α, encodeTuple [P.elt β, c]]) 10 ++
      Schnorr.sc P α ++ pad P (Sw P)) with hs2
  rw [run_rdN (o := 15) (x := 0) (d := 16) (by decide) (by decide) (by decide)
    (encodeTuple [P.elt β, c]) [] N s2 (by simp [hs2, Prog.encodeTuple_single])
    (by simp [hs2, b16]) hN]
  set s3 := Function.update (Function.update s2 15 (s2 15 ++ encodeTuple [P.elt β, c])) 0 []
    with hs3
  have hun := DHM.run_unframeN (o := 11) (x := 15) (by decide) (P.elt β)
    (MultiTapeTM.frame c) s3 (by simp [hs3, hs2, b15, Prog.encodeTuple_cons,
      Prog.encodeTuple_nil])
  rw [length_elt] at hun
  rw [hun, NumberKit.run_emitW]
  have hB := hI.blank19
  have hCs := hI.consts
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    have : j ≠ 0 := by rintro rfl; simp at hj
    have : j ≠ 10 := by rintro rfl; simp at hj
    have : j ≠ 11 := by rintro rfl; simp at hj
    have : j ≠ 15 := by rintro rfl; simp at hj
    simp [*, hB j hj]
  · constructor <;> simp [hs3, hs2, hCs.h3, hCs.h4, hCs.h5, hCs.h6, hCs.h7, hCs.h8, hCs.h9]
  · simp [hs3, hs2, hI.t1]
  · simp [hs3, hs2, b10]
  · simp [hs3, hs2, b11]
  · simp [hs3, hs2]

/-- **The arithmetic of `D`**: `13 := v^α`. -/
theorem run_coreB (hv : P.Valid) (α β : ℕ) (hα : α < P.q) (s : Store 42) (hB : Blank19 s)
    (hC : Consts P s) (h10 : s 10 = Schnorr.sc P α ++ pad P (Sw P))
    (h11 : s 11 = P.elt β ++ [false]) :
    run coreB s = Function.update s 13
      (toBits (DHImpl.W P) (P.g ^ (β * α % P.q) % P.p)) := by
  have hf := DHImpl.valid_facts hv
  have hl11 : (P.elt β ++ [false]).length = DHImpl.W P := by
    simp [length_elt, DHImpl.W]
  have hv11 : val (P.elt β ++ [false]) = P.g ^ β % P.p := by
    rw [DHM.val_append_false, val_elt hv]
  rw [coreB, run_pow uY_inj uY_sc s hB P.p (by rw [show uY 3 = 5 from rfl, hC.h5, DHImpl.val_Mw hv])
    (by rw [show uY 3 = 5 from rfl, hC.h5]; simp) (DHImpl.two_p_le hv)
    (by rw [show uY 1 = 11 from rfl, h11, hl11]) (by rw [show uY 4 = 4 from rfl, hC.h4]; simp)
    (by rw [show uY 1 = 11 from rfl, h11, hv11]; exact Nat.mod_lt _ (by omega))
    (by rw [show uY 4 = 4 from rfl, hC.h4, DHImpl.val_ONEw hv]; omega)]
  simp only [show uY 0 = 13 from rfl, show uY 1 = 11 from rfl, show uY 2 = 10 from rfl,
    show uY 4 = 4 from rfl, hC.h4, h10, h11, hv11, DHImpl.val_ONEw hv, one_mul, val_pad_app,
    val_sc hv hα, pow_val_elt hv]

theorem run_postB (N : ℕ) (t : Store 42) (V K M : List Bool) (h11 : t 11 = V) (h13 : t 13 = K)
    (h20 : t 20 = []) (h1 : t 1 = []) (h15 : t 15 = M) (hV : P.width ≤ V.length)
    (hK : P.width ≤ K.length) (hM : M.length ≤ N) :
    run (postB P secK zLen N) t 1 =
      MultiTapeTM.frame (MultiTapeTM.frame (pwK P secK zLen) ++
        MultiTapeTM.frame (V.take P.width) ++ MultiTapeTM.frame (K.take P.width)) ++ M := by
  simp only [postB, run_seq]
  rw [run_emitW]
  set C := MultiTapeTM.frame (pwK P secK zLen)
  set t2 := Function.update t 20 (t 20 ++ C) with ht2
  rw [run_outG (o := 20) (a := 11) (by decide) _ t2 (by simp [ht2, h11, hV])]
  set t3 := Function.update (Function.update t2 20 (t2 20 ++ MultiTapeTM.frame ((t2 11).take P.width)))
    11 ((t2 11).drop P.width) with ht3
  rw [run_outG (o := 20) (a := 13) (by decide) _ t3 (by simp [ht3, ht2, h13, hK])]
  set t4 := Function.update (Function.update t3 20 (t3 20 ++ MultiTapeTM.frame ((t3 13).take P.width)))
    13 ((t3 13).drop P.width) with ht4
  have e20 : t4 20 = C ++ MultiTapeTM.frame (V.take P.width) ++ MultiTapeTM.frame (K.take P.width) := by
    simp [ht4, ht3, ht2, h20, h11, h13]
  have e1 : (t4 20).length = LH P secK zLen := by
    rw [e20]; simp [C, LH, Prog.length_frame, hV, hK]; omega
  rw [run_outG (o := 1) (a := 20) (by decide) _ t4 (by rw [e1])]
  set t5 := Function.update (Function.update t4 1 (t4 1 ++ MultiTapeTM.frame ((t4 20).take
    (LH P secK zLen)))) 20 ((t4 20).drop (LH P secK zLen)) with ht5
  rw [run_moveN (o := 1) (x := 15) (by decide) N t5]
  have e15 : t5 15 = M := by simp [ht5, ht4, ht3, ht2, h15]
  simp only [Function.update_of_ne (show (1 : Fin 42) ≠ 15 by decide), Function.update_self]
  rw [e15, List.take_of_length_le hM, ht5]
  simp only [Function.update_of_ne (show (1 : Fin 42) ≠ 20 by decide), Function.update_self]
  rw [← e1, List.take_length, e20]
  simp [ht4, ht3, ht2, h1]

/-- **The output of `D`'s first stage** on `(st α, encodeTuple [g^β, c])`:
`encodeTuple [encodeTuple [pwK, g^β, g^{βα}], c]`. -/
theorem out_B (hv : P.Valid) (α β : ℕ) (hα : α < P.q) (c u : List Bool) (N : ℕ)
    (hN : (encodeTuple [P.elt β, c]).length < N) :
    run (postB P secK zLen N) (run coreB (run (setupB P p N) (Function.update (inputStore 0
      (encodeTuple [pwE p, Schnorr.sc P α, encodeTuple [P.elt β, c]])) 2 u))) 1 =
      encodeTuple [encodeTuple [pwK P secK zLen, P.elt β, P.elt (β * α % P.q)], c] := by
  obtain ⟨hB, hC, h1, h10, h11, h15⟩ := setup_B p α β c u N hN
  set s := run (setupB P p N) (Function.update (inputStore 0
      (encodeTuple [pwE p, Schnorr.sc P α, encodeTuple [P.elt β, c]])) 2 u)
  have hcN : (MultiTapeTM.frame c).length ≤ N := by
    have : (encodeTuple [P.elt β, c]).length = 2 * (P.elt β).length + 1 +
        (MultiTapeTM.frame c).length := by
      simp [Prog.encodeTuple_cons, Prog.encodeTuple_nil, Prog.length_frame]
    omega
  rw [run_coreB hv α β hα s hB hC h10 h11]
  rw [run_postB secK zLen N _ (P.elt β ++ [false])
    (toBits (DHImpl.W P) (P.g ^ (β * α % P.q) % P.p)) (MultiTapeTM.frame c)
    (by simp [h11]) (by simp) (by simp [hB 20 (by decide)]) (by simp [h1]) (by simp [h15])
    (by simp [length_elt]) (by simp [DHImpl.W]) hcN]
  simp [DHImpl.take_W, DHImpl.elt_eq, Prog.encodeTuple_cons, Prog.encodeTuple_nil, length_toBits]


/-! #### Glue between the sub-machines -/

/-- Read the frame of `w` from tape `0` onto `20` and decode it onto `22` (`dec1 w`). -/
def setupZ (N : ℕ) : Prog 42 := rdN 20 0 21 N ⨾ dec1P 20 22 23 24 25 26 21 N

theorem dist7Z : Dist7 (20 : Fin 42) 22 23 24 25 26 21 := by
  constructor <;> decide

theorem run_setupZ (N : ℕ) (wh R : List Bool) (s : Store 42) (h0 : s 0 = MultiTapeTM.frame wh ++ R)
    (hb : ∀ j : Fin 42, 20 ≤ j.val → j.val ≤ 26 → s j = []) (hN : wh.length < N) :
    run (setupZ N) s 22 = StreamCipher.dec1 wh ∧ run (setupZ N) s 0 = R ∧
      ∀ j : Fin 42, j ≠ 0 → (j.val < 20 ∨ 26 < j.val) → run (setupZ N) s j = s j := by
  have h21 := hb 21 (by decide) (by decide)
  have h20 := hb 20 (by decide) (by decide)
  have h22 := hb 22 (by decide) (by decide)
  have h25 := hb 25 (by decide) (by decide)
  rw [setupZ, run_seq, run_rdN (o := 20) (x := 0) (d := 21) (by decide) (by decide) (by decide)
    wh R N s h0 h21 hN]
  set s1 := Function.update (Function.update s 20 (s 20 ++ wh)) 0 R with hs1
  have hpres : ∀ j : Fin 42, j ≠ 22 → j ≠ 23 → j ≠ 24 → j ≠ 25 → j ≠ 26 → j ≠ 21 →
      run (dec1P 20 22 23 24 25 26 21 N) s1 j = s1 j := fun j a b c d e f =>
    run_of_preserves _ (lf_dec1P _ _ _ _ _ _ _ N) (dec1P_preserves a b c d e f N) s1
  refine ⟨?_, ?_, ?_⟩
  · rw [run_dec1P dist7Z N s1 (by simp [hs1, h22]) (by simp [hs1, h25]) (by simp [hs1, h21])
      (by simp [hs1, h20]; omega)]
    simp [hs1, h20]
  · rw [hpres 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    simp [hs1]
  · intro j hj0 hj
    have a : j ≠ 22 := by rintro rfl; simp at hj
    have b : j ≠ 23 := by rintro rfl; simp at hj
    have c : j ≠ 24 := by rintro rfl; simp at hj
    have d : j ≠ 25 := by rintro rfl; simp at hj
    have e : j ≠ 26 := by rintro rfl; simp at hj
    have f : j ≠ 21 := by rintro rfl; simp at hj
    have g : j ≠ 20 := by rintro rfl; simp at hj
    rw [hpres j a b c d e f]
    simp [hs1, hj0, g]

/-- The cipher's input: read `wh` and `m`, `k := dec1 wh`. -/
def setupK (N : ℕ) : Prog 42 := setupZ N ⨾ rdN 28 0 27 N

/-- Output `frame (encodeTuple [pwC, k, m]) ++ T`. -/
def postK (pw : List Bool) (N nn : ℕ) : Prog 42 :=
  emitW 30 (MultiTapeTM.frame pw) ⨾ frmN 30 22 N ⨾ frmN 30 28 N ⨾ frmN 1 30 nn ⨾ moveN 1 0 nn

/-- The trivial arithmetic core of the glue machines. -/
def coreT : Prog 42 := Prog.nop 0

/-- **The glue before the cipher**: on `frame wh ++ frame m ++ T`, output
`frame (encodeTuple [pw, dec1 wh, m]) ++ T`. -/
theorem out_K (pw wh m T u : List Bool) (N nn : ℕ) (hw : wh.length < N) (hm : m.length < N)
    (hC : (encodeTuple [pw, StreamCipher.dec1 wh, m]).length ≤ nn) (hT : T.length ≤ nn) :
    run (postK pw N nn) (run coreT (run (setupK N) (Function.update (inputStore 0
      (MultiTapeTM.frame wh ++ MultiTapeTM.frame m ++ T)) 2 u))) 1 =
      MultiTapeTM.frame (encodeTuple [pw, StreamCipher.dec1 wh, m]) ++ T := by
  set s0 := Function.update (inputStore (0 : Fin 42) (MultiTapeTM.frame wh ++ MultiTapeTM.frame m ++ T))
    2 u with hs0
  have hb0 : ∀ j : Fin 42, j ≠ 0 → j ≠ 2 → s0 j = [] := by
    intro j h0 h2; simp [hs0, inputStore, h0, h2]
  obtain ⟨z22, z0, zo⟩ := run_setupZ N wh (MultiTapeTM.frame m ++ T) s0
    (by simp [hs0, inputStore, List.append_assoc])
    (fun j h1 h2 => hb0 j (by rintro rfl; simp at h1) (by rintro rfl; simp at h1)) hw
  set s1 := run (setupZ N) s0 with hs1
  rw [setupK, run_seq, ← hs1, coreT, run_nop]
  rw [run_rdN (o := 28) (x := 0) (d := 27) (by decide) (by decide) (by decide) m T N s1 z0
    (by rw [zo 27 (by decide) (by decide)]; exact hb0 27 (by decide) (by decide)) hm]
  have e28 : s1 28 = [] := by rw [zo 28 (by decide) (by decide)]; exact hb0 28 (by decide) (by decide)
  have e30 : s1 30 = [] := by rw [zo 30 (by decide) (by decide)]; exact hb0 30 (by decide) (by decide)
  have e1 : s1 1 = [] := by rw [zo 1 (by decide) (by decide)]; exact hb0 1 (by decide) (by decide)
  set s2 := Function.update (Function.update s1 28 (s1 28 ++ m)) 0 T with hs2
  simp only [postK, run_seq]
  rw [run_emitW]
  set s3 := Function.update s2 30 (s2 30 ++ MultiTapeTM.frame pw) with hs3
  have hk : (s3 22).length ≤ N := by
    simp [hs3, hs2, z22]; exact (length_dec1_le wh).trans hw.le
  rw [run_frmN (o := 30) (a := 22) (by decide) N s3 hk]
  set s4 := Function.update (Function.update s3 30 (s3 30 ++ MultiTapeTM.frame (s3 22))) 22 []
    with hs4
  rw [run_frmN (o := 30) (a := 28) (by decide) N s4 (by simp [hs4, hs3, hs2, e28]; omega)]
  set s5 := Function.update (Function.update s4 30 (s4 30 ++ MultiTapeTM.frame (s4 28))) 28 []
    with hs5
  have e530 : s5 30 = encodeTuple [pw, StreamCipher.dec1 wh, m] := by
    simp [hs5, hs4, hs3, hs2, e28, e30, z22, Prog.encodeTuple_cons, Prog.encodeTuple_nil]
  have e51 : s5 1 = [] := by simp [hs5, hs4, hs3, hs2, e1]
  have e50 : s5 0 = T := by simp [hs5, hs4, hs3, hs2]
  rw [run_frmN (o := 1) (a := 30) (by decide) nn s5 (by rw [e530]; exact hC)]
  rw [run_moveN (o := 1) (x := 0) (by decide)]
  simp only [Function.update_of_ne (show (1 : Fin 42) ≠ 0 by decide),
    Function.update_of_ne (show (0 : Fin 42) ≠ 30 by decide),
    Function.update_of_ne (show (0 : Fin 42) ≠ 1 by decide),
    Function.update_of_ne (show (1 : Fin 42) ≠ 30 by decide), Function.update_self]
  rw [e51, e50, e530, List.take_of_length_le hT, List.nil_append]


/-- `E`'s output: `frame (frame v ++ frame c)`, `v` the frame left on tape `0`. -/
def postZE (N nn : ℕ) : Prog 42 := moveN 30 0 N ⨾ frmN 30 22 N ⨾ frmN 1 30 nn

/-- `D`'s output: `frame (true :: m')`. -/
def postZD (N nn : ℕ) : Prog 42 := emitW 30 [true] ⨾ moveN 30 22 N ⨾ frmN 1 30 nn

theorem out_ZE (we v u : List Bool) (N nn : ℕ) (hw : we.length < N)
    (hv : (MultiTapeTM.frame v).length ≤ N)
    (hC : (encodeTuple [v, StreamCipher.dec1 we]).length ≤ nn) :
    run (postZE N nn) (run coreT (run (setupZ N) (Function.update (inputStore 0
      (MultiTapeTM.frame we ++ MultiTapeTM.frame v)) 2 u))) 1 =
      encodeTuple [encodeTuple [v, StreamCipher.dec1 we]] := by
  set s0 := Function.update (inputStore (0 : Fin 42) (MultiTapeTM.frame we ++ MultiTapeTM.frame v))
    2 u with hs0
  have hb0 : ∀ j : Fin 42, j ≠ 0 → j ≠ 2 → s0 j = [] := by
    intro j h0 h2; simp [hs0, inputStore, h0, h2]
  obtain ⟨z22, z0, zo⟩ := run_setupZ N we (MultiTapeTM.frame v) s0
    (by simp [hs0, inputStore])
    (fun j h1 h2 => hb0 j (by rintro rfl; simp at h1) (by rintro rfl; simp at h1)) hw
  set s1 := run (setupZ N) s0 with hs1
  rw [coreT, run_nop]
  have e30 : s1 30 = [] := by rw [zo 30 (by decide) (by decide)]; exact hb0 30 (by decide) (by decide)
  have e1 : s1 1 = [] := by rw [zo 1 (by decide) (by decide)]; exact hb0 1 (by decide) (by decide)
  simp only [postZE, run_seq]
  rw [run_moveN (o := 30) (x := 0) (by decide)]
  set s2 := Function.update (Function.update s1 30 (s1 30 ++ (s1 0).take N)) 0 ((s1 0).drop N)
    with hs2
  rw [run_frmN (o := 30) (a := 22) (by decide) N s2 (by
    simp [hs2, z22]; exact (length_dec1_le we).trans hw.le)]
  set s3 := Function.update (Function.update s2 30 (s2 30 ++ MultiTapeTM.frame (s2 22))) 22 []
    with hs3
  have e330 : s3 30 = encodeTuple [v, StreamCipher.dec1 we] := by
    simp [hs3, hs2, e30, z0, z22, List.take_of_length_le hv, Prog.encodeTuple_cons,
      Prog.encodeTuple_nil]
  have e31 : s3 1 = [] := by simp [hs3, hs2, e1]
  rw [run_frmN (o := 1) (a := 30) (by decide) nn s3 (by rw [e330]; exact hC)]
  simp only [Function.update_of_ne (show (1 : Fin 42) ≠ 30 by decide), Function.update_self]
  rw [e31, e330, List.nil_append, Prog.encodeTuple_single]

theorem out_ZD (wd u : List Bool) (N nn : ℕ) (hw : wd.length < N) (hC : wd.length + 1 ≤ nn) :
    run (postZD N nn) (run coreT (run (setupZ N) (Function.update (inputStore 0
      (MultiTapeTM.frame wd)) 2 u))) 1 = encodeTuple [true :: StreamCipher.dec1 wd] := by
  set s0 := Function.update (inputStore (0 : Fin 42) (MultiTapeTM.frame wd)) 2 u with hs0
  have hb0 : ∀ j : Fin 42, j ≠ 0 → j ≠ 2 → s0 j = [] := by
    intro j h0 h2; simp [hs0, inputStore, h0, h2]
  obtain ⟨z22, z0, zo⟩ := run_setupZ N wd [] s0 (by simp [hs0, inputStore])
    (fun j h1 h2 => hb0 j (by rintro rfl; simp at h1) (by rintro rfl; simp at h1)) hw
  set s1 := run (setupZ N) s0 with hs1
  rw [coreT, run_nop]
  have e30 : s1 30 = [] := by rw [zo 30 (by decide) (by decide)]; exact hb0 30 (by decide) (by decide)
  have e1 : s1 1 = [] := by rw [zo 1 (by decide) (by decide)]; exact hb0 1 (by decide) (by decide)
  have hk := (length_dec1_le wd).trans hw.le
  have hk' := length_dec1_le wd
  simp only [postZD, run_seq]
  rw [run_emitW]
  rw [run_moveN (o := 30) (x := 22) (by decide)]
  set s3 := Function.update (Function.update (Function.update s1 30 (s1 30 ++ [true])) 30
    (Function.update s1 30 (s1 30 ++ [true]) 30 ++
      (Function.update s1 30 (s1 30 ++ [true]) 22).take N)) 22
    ((Function.update s1 30 (s1 30 ++ [true]) 22).drop N) with hs3
  have e330 : s3 30 = true :: StreamCipher.dec1 wd := by
    simp [hs3, e30, z22, List.take_of_length_le hk]
  have e31 : s3 1 = [] := by simp [hs3, e1]
  rw [run_frmN (o := 1) (a := 30) (by decide) nn s3 (by rw [e330]; simp; omega)]
  simp only [Function.update_of_ne (show (1 : Fin 42) ≠ 30 by decide), Function.update_self]
  rw [e31, e330, List.nil_append, Prog.encodeTuple_single]


/-! #### Shapes -/

theorem lf_moveN (o x : Fin 42) : ∀ n, (moveN o x n).LoopFree
  | 0 => trivial
  | n + 1 => ⟨trivial, trivial, lf_moveN o x n⟩

theorem pcount_moveN (o x : Fin 42) : ∀ n, pcount (moveN o x n) = 2 * n + 1
  | 0 => rfl
  | n + 1 => by simp only [moveN, pcount, pcount_moveN o x n]; ring

theorem lf_emitW' (o : Fin 42) (C : List Bool) : (emitW o C).LoopFree := DHM.lf_emitW o C

theorem cf_prim (a : Prim 42) : (Prog.prim a).CoinFree := rfl

variable (P)

/-- The number of primitives of the coins and the setup of `G`. -/
def AG (t : ℕ) : ℕ := 3 * t + 1 + pcount (setupC P)
/-- The number of primitives of the output of `G`. -/
def BG : ℕ := pcount (postP1 P)

theorem shapeG (t : ℕ) : Shape t (setupC P) coreP1 (postP1 P) (AG P t) (BG P) where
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
  pc_pre := le_rfl
  pc_post := le_rfl

/-- The number of primitives of the coins and the setup of `E`'s first stage. -/
def AA (t : ℕ) : ℕ := 3 * t + 1 + pcount (setupA P p)
/-- The number of primitives of the output of `E`'s first stage. -/
def BA (N : ℕ) : ℕ := pcount (postA P secK zLen N)

theorem shapeA (t N : ℕ) :
    Shape t (setupA P p) coreA (postA P secK zLen N) (AA P p t) (BA P secK zLen N) where
  lf_setup := ⟨lf_setupC P, lf_dropN' _, lf_rd _ _ _⟩
  cf_setup := cf_seq (cf_setupC P) (cf_seq (cf_dropN _) (cf_rd _ _ _))
  wf_setup := ⟨wf_setupC P, NumberKit.wf_dropN _ _, wf_rd _ _ _⟩
  ng_core := rfl
  wf_core := ⟨WF.map uZ_inj ModArith.wf_mulModP, WF.map uS1_inj ModArith.wf_powModP,
    WF.map uX_inj ModArith.wf_powModP⟩
  tbC_core := by
    simp only [coreA, tbC, Prog.tbC_map, ModArith.tbC_mulModP, ModArith.tbC_powModP]; omega
  tbD_core := by
    simp only [coreA, tbD, Prog.tbD_map, ModArith.tbD_mulModP, ModArith.tbD_powModP]; omega
  lf_post := ⟨trivial, lf_emitW' _ _, lf_outG _ _ _, lf_outG _ _ _, lf_outG _ _ _, lf_moveN _ _ _,
    lf_outG _ _ _⟩
  cf_post := cf_seq (cf_prim _) (cf_seq (cf_emitW _ _) (cf_seq (cf_outG _ _ _) (cf_seq
    (cf_outG _ _ _) (cf_seq (cf_outG _ _ _) (cf_seq (NumberKit.coinFree_moveN _ _ _)
      (cf_outG _ _ _))))))
  wf_post := wf_of_lf _ ⟨trivial, lf_emitW' _ _, lf_outG _ _ _, lf_outG _ _ _, lf_outG _ _ _,
    lf_moveN _ _ _, lf_outG _ _ _⟩
  pc_pre := le_rfl
  pc_post := le_rfl

/-- The number of primitives of the setup of `D`'s first stage. -/
def AB (N : ℕ) : ℕ := 3 * 0 + 1 + pcount (setupB P p N)
/-- The number of primitives of the output of `D`'s first stage. -/
def BB (N : ℕ) : ℕ := pcount (postB P secK zLen N)

theorem lf_setupB (N : ℕ) : (setupB P p N).LoopFree :=
  ⟨lf_setupC P, lf_dropN' _, lf_rd _ _ _, lf_rdN _ _ _ _, DHM.lf_unframeN _ _ _, lf_emitW' _ _⟩

theorem lf_postB (N : ℕ) : (postB P secK zLen N).LoopFree :=
  ⟨lf_emitW' _ _, lf_outG _ _ _, lf_outG _ _ _, lf_outG _ _ _, lf_moveN _ _ _⟩

theorem shapeB (N : ℕ) :
    Shape 0 (setupB P p N) coreB (postB P secK zLen N) (AB P p N) (BB P secK zLen N) where
  lf_setup := lf_setupB P p N
  cf_setup := cf_seq (cf_setupC P) (cf_seq (cf_dropN _) (cf_seq (cf_rd _ _ _) (cf_seq
    (cf_rdN _ _ _ _) (cf_seq (DHM.cf_unframeN _ _ _) (cf_emitW _ _)))))
  wf_setup := wf_of_lf _ (lf_setupB P p N)
  ng_core := rfl
  wf_core := WF.map uY_inj ModArith.wf_powModP
  tbC_core := by simp only [coreB, Prog.tbC_map, ModArith.tbC_powModP]; omega
  tbD_core := by simp only [coreB, Prog.tbD_map, ModArith.tbD_powModP]; omega
  lf_post := lf_postB P secK zLen N
  cf_post := cf_seq (cf_emitW _ _) (cf_seq (cf_outG _ _ _) (cf_seq (cf_outG _ _ _) (cf_seq
    (cf_outG _ _ _) (NumberKit.coinFree_moveN _ _ _))))
  wf_post := wf_of_lf _ (lf_postB P secK zLen N)
  pc_pre := le_rfl
  pc_post := le_rfl

variable {P}

theorem lf_setupZ (N : ℕ) : (setupZ N).LoopFree := ⟨lf_rdN _ _ _ _, lf_dec1P _ _ _ _ _ _ _ _⟩
theorem cf_setupZ (N : ℕ) : (setupZ N).CoinFree := cf_seq (cf_rdN _ _ _ _) (cf_dec1P _ _ _ _ _ _ _ _)
theorem lf_setupK (N : ℕ) : (setupK N).LoopFree := ⟨lf_setupZ N, lf_rdN _ _ _ _⟩
theorem cf_setupK (N : ℕ) : (setupK N).CoinFree := cf_seq (cf_setupZ N) (cf_rdN _ _ _ _)
theorem lf_postK (pw : List Bool) (N nn : ℕ) : (postK pw N nn).LoopFree :=
  ⟨lf_emitW' _ _, lf_frmN _ _ _, lf_frmN _ _ _, lf_frmN _ _ _, lf_moveN _ _ _⟩
theorem cf_postK (pw : List Bool) (N nn : ℕ) : (postK pw N nn).CoinFree :=
  cf_seq (cf_emitW _ _) (cf_seq (cf_frmN _ _ _) (cf_seq (cf_frmN _ _ _) (cf_seq (cf_frmN _ _ _)
    (NumberKit.coinFree_moveN _ _ _))))
theorem lf_postZE (N nn : ℕ) : (postZE N nn).LoopFree :=
  ⟨lf_moveN _ _ _, lf_frmN _ _ _, lf_frmN _ _ _⟩
theorem cf_postZE (N nn : ℕ) : (postZE N nn).CoinFree :=
  cf_seq (NumberKit.coinFree_moveN _ _ _) (cf_seq (cf_frmN _ _ _) (cf_frmN _ _ _))
theorem lf_postZD (N nn : ℕ) : (postZD N nn).LoopFree :=
  ⟨lf_emitW' _ _, lf_moveN _ _ _, lf_frmN _ _ _⟩
theorem cf_postZD (N nn : ℕ) : (postZD N nn).CoinFree :=
  cf_seq (cf_emitW _ _) (cf_seq (NumberKit.coinFree_moveN _ _ _) (cf_frmN _ _ _))

/-- A glue machine's shape: a loop-free coin-free setup and output, the trivial core. -/
theorem shapeT {setup post : Prog 42} (hls : setup.LoopFree) (hcs : setup.CoinFree)
    (hlp : post.LoopFree) (hcp : post.CoinFree) :
    Shape 0 setup coreT post (3 * 0 + 1 + pcount setup) (pcount post) where
  lf_setup := hls
  cf_setup := hcs
  wf_setup := wf_of_lf _ hls
  ng_core := rfl
  wf_core := trivial
  tbC_core := by simp [coreT, Prog.nop, tbC]
  tbD_core := by simp [coreT, Prog.nop, tbD]
  lf_post := hlp
  cf_post := hcp
  wf_post := wf_of_lf _ hlp
  pc_pre := le_rfl
  pc_post := le_rfl


theorem shapeK (pw : List Bool) (N nn : ℕ) : Shape 0 (setupK N) coreT (postK pw N nn)
    (3 * 0 + 1 + pcount (setupK N)) (pcount (postK pw N nn)) :=
  shapeT (lf_setupK N) (cf_setupK N) (lf_postK pw N nn) (cf_postK pw N nn)
theorem shapeZE (N nn : ℕ) : Shape 0 (setupZ N) coreT (postZE N nn)
    (3 * 0 + 1 + pcount (setupZ N)) (pcount (postZE N nn)) :=
  shapeT (lf_setupZ N) (cf_setupZ N) (lf_postZE N nn) (cf_postZE N nn)
theorem shapeZD (N nn : ℕ) : Shape 0 (setupZ N) coreT (postZD N nn)
    (3 * 0 + 1 + pcount (setupZ N)) (pcount (postZD N nn)) :=
  shapeT (lf_setupZ N) (cf_setupZ N) (lf_postZD N nn) (cf_postZD N nn)

/-! ### The machines of `G`, `E`, `D` -/

section Machines

variable (P : DLog.ZpParams) (p : PKE.Params) (secK secS zLen t : ℕ) (h : Impl KDF.sig)
  (e : Impl Cipher.sig)

/-- The bound on the variable-length words the glue handles. -/
def Nb : ℕ :=
  2 * ((pwE p).length + (pwK P secK zLen).length + (pwC p secS zLen).length +
    (encFinset p.msgLens).length + (h.machine KDF.Alg.eval).time +
    (e.machine Cipher.Alg.enc).time + (e.machine Cipher.Alg.dec).time) + 8 * P.width + 10

/-- The bound on the inputs of the stages. -/
def nn : ℕ := 8 * Nb P p secK secS zLen h e

/-- `G`: `α ← R mod q`, output `(g^α, st α)` (Schnorr's `P₁` machine). -/
noncomputable def machG : Machine := machB t (setupC P) coreP1 (postP1 P) 0

/-- `E`, first stage. -/
noncomputable def machA : Machine :=
  machB t (setupA P p) coreA (postA P secK zLen (Nb P p secK secS zLen h e))
    (nn P p secK secS zLen h e)

/-- `D`, first stage. -/
noncomputable def machB0 : Machine :=
  machB 0 (setupB P p (Nb P p secK secS zLen h e)) coreB
    (postB P secK zLen (Nb P p secK secS zLen h e)) (nn P p secK secS zLen h e)

/-- The glue before the cipher. -/
noncomputable def machK : Machine :=
  machB 0 (setupK (Nb P p secK secS zLen h e)) coreT
    (postK (pwC p secS zLen) (Nb P p secK secS zLen h e) (nn P p secK secS zLen h e))
    (nn P p secK secS zLen h e)

/-- `E`'s output glue. -/
noncomputable def machZE : Machine :=
  machB 0 (setupZ (Nb P p secK secS zLen h e)) coreT
    (postZE (Nb P p secK secS zLen h e) (nn P p secK secS zLen h e)) (nn P p secK secS zLen h e)

/-- `D`'s output glue. -/
noncomputable def machZD : Machine :=
  machB 0 (setupZ (Nb P p secK secS zLen h e)) coreT
    (postZD (Nb P p secK secS zLen h e) (nn P p secK secS zLen h e)) (nn P p secK secS zLen h e)

/-- **`E`**: the first stage, `H` with `(m, v)` carried along, the glue, `E_s` with `v` carried
along, the output glue. -/
noncomputable def encM : Machine :=
  (machA P p secK secS zLen t h e).andThenLin
    ((Carry.onFirst (h.machine KDF.Alg.eval) (nn P p secK secS zLen h e)).andThenLin
      ((machK P p secK secS zLen h e).andThenLin
        ((Carry.onFirst (e.machine Cipher.Alg.enc) (nn P p secK secS zLen h e)).andThenLin
          (machZE P p secK secS zLen h e))))

/-- **`D`**: the first stage, `H` with `c` carried along, the glue, `D_s`, the output glue. -/
noncomputable def decM : Machine :=
  (machB0 P p secK secS zLen h e).andThenLin
    ((Carry.onFirst (h.machine KDF.Alg.eval) (nn P p secK secS zLen h e)).andThenLin
      ((machK P p secK secS zLen h e).andThenLin
        ((Carry.onFirst (e.machine Cipher.Alg.dec) (nn P p secK secS zLen h e)).andThenLin
          (machZD P p secK secS zLen h e))))

theorem deterministic_decM : (decM P p secK secS zLen h e).Deterministic := by
  have hK := deterministic_machB (shapeK (pwC p secS zLen) (Nb P p secK secS zLen h e)
    (nn P p secK secS zLen h e)) (nn P p secK secS zLen h e)
  have hZ := deterministic_machB (shapeZD (Nb P p secK secS zLen h e)
    (nn P p secK secS zLen h e)) (nn P p secK secS zLen h e)
  have hB := deterministic_machB (shapeB P p secK zLen (Nb P p secK secS zLen h e))
    (nn P p secK secS zLen h e)
  refine Carry.deterministic_andThenLin _ _ hB (Carry.deterministic_andThenLin _ _
    (Carry.deterministic_onFirst _ (h.deterministic KDF.Alg.eval rfl) _)
    (Carry.deterministic_andThenLin _ _ hK (Carry.deterministic_andThenLin _ _
      (Carry.deterministic_onFirst _ (e.deterministic Cipher.Alg.dec rfl) _) hZ)))

/-- **The ElGamal implementation.** -/
noncomputable def impl : Impl PKE.sig where
  machine a := if a = PKE.Alg.keyGen then machG P t
    else if a = PKE.Alg.enc then encM P p secK secS zLen t h e
    else decM P p secK secS zLen h e
  deterministic a ha := by
    by_cases h0 : a = PKE.Alg.keyGen
    · subst h0; exact absurd ha (by decide)
    · by_cases h1 : a = PKE.Alg.enc
      · subst h1; exact absurd ha (by decide)
      · simp only [h0, h1, if_false]
        exact deterministic_decM P p secK secS zLen h e

end Machines

/-! ### The laws -/

section Laws

variable (P : DLog.ZpParams) (p : PKE.Params) (secK secS zLen t : ℕ) (h : Impl KDF.sig)
  (e : Impl Cipher.sig)

theorem bind_coins {X : Type} (q : ℕ) (G : ℕ → PMF X) :
    (BitString.uniformList t).bind (fun u => G (val u % q)) =
      (NumberKit.expSampler q t).bind G := by
  have hm : (BitString.uniformList t).map (fun u => val u % q) = NumberKit.expSampler q t := by
    have h1 := DHImpl.map_coins t q (fun a => a)
    rw [h1]
    exact PMF.map_id _
  rw [← hm, PMF.bind_map]
  rfl

theorem len_tuple2 (a b : List Bool) :
    (encodeTuple [a, b]).length = 2 * a.length + 2 * b.length + 2 := PRFMAC.length_two a b
theorem len_tuple3 (a b c : List Bool) :
    (encodeTuple [a, b, c]).length = 2 * a.length + 2 * b.length + 2 * c.length + 3 :=
  PRFMAC.length_three a b c

variable {P}

theorem law_keyGen (hv : P.Valid) :
    PKE.keyGen p (impl P p secK secS zLen t h e) =
      (NumberKit.expSampler P.q t).map fun α => (P.elt α, Schnorr.sc P α) := by
  rw [PKE.keyGen, DHImpl.out2_of_run (impl P p secK secS zLen t h e) PKE.Alg.keyGen _ _
    (BitString.uniformList t) (fun u => P.elt (val u % P.q)) (fun u => Schnorr.sc P (val u % P.q))
    rfl ?_]
  · exact DHImpl.map_coins t P.q (fun a => (P.elt a, Schnorr.sc P a))
  · simp only [impl, if_pos rfl, ↓reduceIte]
    rw [machG, run_machB (shapeG P t)]
    congr 1
    funext u
    rw [out_P1 hv _ u, grp_eq, val_gen_pow, DHImpl.elt_eq]

/-- **The output law of `E`** on `(g^α, m)`: `β ← D`, `w_H ← H(pwK, g^β, g^{αβ})`,
`w_E ← E_s(pwC, dec1 w_H, m)`, output `encodeTuple [encodeTuple [g^β, dec1 w_E]]`. -/
theorem run_encM (hv : P.Valid) (α : ℕ) (m : List Bool) (hm : PKE.IsMsg p m) :
    (encM P p secK secS zLen t h e).run (encodeTuple [pwE p, P.elt α, m]) =
      (NumberKit.expSampler P.q t).bind fun β =>
        ((h.machine KDF.Alg.eval).run (encodeTuple [pwK P secK zLen, P.elt β,
          P.elt (α * β % P.q)])).bind fun wh =>
          ((e.machine Cipher.Alg.enc).run (encodeTuple [pwC p secS zLen, StreamCipher.dec1 wh,
            m])).map fun we => encodeTuple [encodeTuple [P.elt β, StreamCipher.dec1 we]] := by
  set N := Nb P p secK secS zLen h e with hN
  set n := nn P p secK secS zLen h e with hn
  have hn8 : n = 8 * N := rfl
  have hmL : m.length ≤ (encFinset p.msgLens).length := le_length_encFinset hm
  have hNdef : N = 2 * ((pwE p).length + (pwK P secK zLen).length + (pwC p secS zLen).length +
      (encFinset p.msgLens).length + (h.machine KDF.Alg.eval).time +
      (e.machine Cipher.Alg.enc).time + (e.machine Cipher.Alg.dec).time) + 8 * P.width + 10 := rfl
  have hx : (encodeTuple [pwE p, P.elt α, m]).length ≤ n + 1 := by
    rw [len_tuple3, length_elt]; omega
  rw [encM, Machine.run_andThenLin, machA, run_machB (shapeA P p secK zLen t N) n _,
    List.take_of_length_le hx, PMF.bind_map]
  have hA : ∀ u, (fun u => run (postA P secK zLen N) (run coreA (run (setupA P p)
      (Function.update (inputStore 0 (encodeTuple [pwE p, P.elt α, m])) 2 u))) 1) u =
      encodeTuple [encodeTuple [pwK P secK zLen, P.elt (val u % P.q),
        P.elt (α * (val u % P.q) % P.q)], m, P.elt (val u % P.q)] := fun u =>
    out_A p secK zLen hv α m u N (by rw [Prog.length_frame]; omega)
  simp only [Function.comp_def, hA]
  rw [bind_coins t P.q (fun β => ((Carry.onFirst (h.machine KDF.Alg.eval) n).andThenLin
      ((machK P p secK secS zLen h e).andThenLin
        ((Carry.onFirst (e.machine Cipher.Alg.enc) n).andThenLin
          (machZE P p secK secS zLen h e)))).run
      (encodeTuple [encodeTuple [pwK P secK zLen, P.elt β, P.elt (α * β % P.q)], m, P.elt β]))]
  congr 1
  funext β
  set Hin := encodeTuple [pwK P secK zLen, P.elt β, P.elt (α * β % P.q)] with hHin
  have hHl : Hin.length = 2 * (pwK P secK zLen).length + 4 * P.width + 3 := by
    rw [hHin, len_tuple3, length_elt, length_elt]; ring
  rw [Machine.run_andThenLin, Prog.encodeTuple_cons, Carry.run_onFirst _ n Hin _ (by
    rw [List.length_append, Prog.length_frame, len_tuple2, length_elt, hHl]; omega), PMF.bind_map]
  apply Probability.PMF.bind_congr_on_support
  intro wh hwh
  have hwl := length_le_time_of_mem _ _ _ hwh
  have hdl := length_dec1_le wh
  simp only [Function.comp_apply]
  have e1 : MultiTapeTM.frame wh ++ encodeTuple [m, P.elt β] =
      MultiTapeTM.frame wh ++ MultiTapeTM.frame m ++ MultiTapeTM.frame (P.elt β) := by
    simp [Prog.encodeTuple_cons, Prog.encodeTuple_nil]
  set Cin := encodeTuple [pwC p secS zLen, StreamCipher.dec1 wh, m] with hCin
  have hCl : Cin.length ≤ N := by rw [hCin, len_tuple3]; omega
  rw [e1, Machine.run_andThenLin, machK, run_machB_zero (shapeK _ _ _) n _ (by
      simp only [List.length_append, Prog.length_frame, length_elt]; omega),
    out_K _ wh m _ [] N n (by omega) (by omega) (le_trans hCl (by omega))
      (by rw [Prog.length_frame, length_elt]; omega), PMF.pure_bind,
    Machine.run_andThenLin, Carry.run_onFirst _ n Cin _ (by
      rw [List.length_append, Prog.length_frame, Prog.length_frame, length_elt]; omega),
    PMF.bind_map, ← PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro we hwe
  have hel := length_le_time_of_mem _ _ _ hwe
  have hdel := length_dec1_le we
  simp only [Function.comp_apply]
  rw [machZE, run_machB_zero (shapeZE _ _) n _ (by
      simp only [List.length_append, Prog.length_frame, length_elt]; omega),
    out_ZE we (P.elt β) [] N n (by omega) (by rw [Prog.length_frame, length_elt]; omega)
      (by rw [len_tuple2, length_elt]; omega)]


theorem machine_enc : (impl P p secK secS zLen t h e).machine PKE.Alg.enc =
    encM P p secK secS zLen t h e := by
  simp [impl, PKE.Alg.enc, PKE.Alg.keyGen]

theorem machine_dec : (impl P p secK secS zLen t h e).machine PKE.Alg.dec =
    decM P p secK secS zLen h e := by
  simp [impl, PKE.Alg.enc, PKE.Alg.keyGen, PKE.Alg.dec]

/-- **`E` has the law of the scheme.** -/
theorem law_enc (hv : P.Valid) (α : ℕ) (m : List Bool) (hm : PKE.IsMsg p m) :
    PKE.enc p (impl P p secK secS zLen t h e) (P.elt α) m =
      (NumberKit.expSampler P.q t).bind fun β =>
        (KDF.eval (ElGamal.kdfParams P secK zLen) h (P.elt β) (P.elt (α * β % P.q))).bind fun k =>
          (Cipher.enc (ElGamal.cipherParams secS zLen p.msgLens) e k m).map fun c =>
            encodeTuple [P.elt β, c] := by
  rw [PKE.enc, Glue.out1_eq_map _ _ rfl, machine_enc,
    show PKE.paramsWord p = pwE p from rfl, run_encM p secK secS zLen t h e hv α m hm, PMF.map_bind]
  congr 1
  funext β
  rw [KDF.eval, Glue.out1_eq_map _ _ rfl, PMF.bind_map, PMF.map_bind]
  congr 1
  funext wh
  rw [Function.comp_apply, Cipher.enc, Glue.out1_eq_map _ _ rfl, PMF.map_comp, PMF.map_comp]
  congr 1
  funext we
  simp [PRFMAC.dec1_encodeTuple_single]

/-- **The output law of `D`** on `(st α, encodeTuple [g^β, c])`. -/
theorem run_decM (hv : P.Valid) (α β : ℕ) (hα : α < P.q) (c : List Bool)
    (hc : c.length ≤ (e.machine Cipher.Alg.enc).time) :
    (decM P p secK secS zLen h e).run
        (encodeTuple [pwE p, Schnorr.sc P α, encodeTuple [P.elt β, c]]) =
      ((h.machine KDF.Alg.eval).run (encodeTuple [pwK P secK zLen, P.elt β,
          P.elt (β * α % P.q)])).bind fun wh =>
        ((e.machine Cipher.Alg.dec).run (encodeTuple [pwC p secS zLen, StreamCipher.dec1 wh,
          c])).map fun wd => encodeTuple [true :: StreamCipher.dec1 wd] := by
  set N := Nb P p secK secS zLen h e with hN
  set n := nn P p secK secS zLen h e with hn
  have hn8 : n = 8 * N := rfl
  have hNdef : N = 2 * ((pwE p).length + (pwK P secK zLen).length + (pwC p secS zLen).length +
      (encFinset p.msgLens).length + (h.machine KDF.Alg.eval).time +
      (e.machine Cipher.Alg.enc).time + (e.machine Cipher.Alg.dec).time) + 8 * P.width + 10 := rfl
  have hSw := Sw_le hv
  have hct : (encodeTuple [P.elt β, c]).length < N := by rw [len_tuple2, length_elt]; omega
  have hx : (encodeTuple [pwE p, Schnorr.sc P α, encodeTuple [P.elt β, c]]).length ≤ n + 1 := by
    rw [len_tuple3, len_tuple2, length_elt, length_sc]; omega
  rw [decM, Machine.run_andThenLin, machB0, run_machB_zero (shapeB P p secK zLen N) n _ hx,
    out_B p secK zLen hv α β hα c [] N hct, PMF.pure_bind]
  set Hin := encodeTuple [pwK P secK zLen, P.elt β, P.elt (β * α % P.q)] with hHin
  have hHl : Hin.length = 2 * (pwK P secK zLen).length + 4 * P.width + 3 := by
    rw [hHin, len_tuple3, length_elt, length_elt]; ring
  rw [Machine.run_andThenLin, Prog.encodeTuple_cons, Carry.run_onFirst _ n Hin _ (by
    rw [List.length_append, Prog.length_frame, Prog.encodeTuple_single, Prog.length_frame, hHl];
    omega), PMF.bind_map]
  apply Probability.PMF.bind_congr_on_support
  intro wh hwh
  have hwl := length_le_time_of_mem _ _ _ hwh
  have hdl := length_dec1_le wh
  simp only [Function.comp_apply]
  have e1 : MultiTapeTM.frame wh ++ encodeTuple [c] =
      MultiTapeTM.frame wh ++ MultiTapeTM.frame c ++ [] := by
    simp [Prog.encodeTuple_cons, Prog.encodeTuple_nil]
  set Cin := encodeTuple [pwC p secS zLen, StreamCipher.dec1 wh, c] with hCin
  have hCl : Cin.length ≤ N := by rw [hCin, len_tuple3]; omega
  rw [e1, Machine.run_andThenLin, machK, run_machB_zero (shapeK _ _ _) n _ (by
      simp only [List.length_append, Prog.length_frame, List.length_nil]; omega),
    out_K _ wh c _ [] N n (by omega) (by omega) (le_trans hCl (by omega)) (by simp),
    PMF.pure_bind, List.append_nil,
    Machine.run_andThenLin, Carry.run_onFirst_of _ n Cin [] (by rw [hCin, List.append_nil]) (by
      rw [Prog.length_frame, ← hCin]; omega),
    PMF.bind_map, ← PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro wd hwd
  have hdw := length_le_time_of_mem _ _ _ hwd
  simp only [Function.comp_apply, List.append_nil]
  rw [machZD, run_machB_zero (shapeZD _ _) n _ (by rw [Prog.length_frame]; omega),
    out_ZD wd [] N n (by omega) (by omega)]

/-- **`D` has the law of the scheme** on honest ciphertexts. -/
theorem law_dec (hv : P.Valid) (α : ℕ) (hα : α ∈ (NumberKit.expSampler P.q t).support)
    (β : ℕ) (k : List Bool)
    (hk : k ∈ (KDF.eval (ElGamal.kdfParams P secK zLen) h (P.elt β)
      (P.elt (α * β % P.q))).support) (m : List Bool)
    (c : List Bool) (hc : c ∈ (Cipher.enc (ElGamal.cipherParams secS zLen p.msgLens) e k m).support) :
    PKE.dec p (impl P p secK secS zLen t h e) (Schnorr.sc P α) (encodeTuple [P.elt β, c]) =
      (Cipher.dec (ElGamal.cipherParams secS zLen p.msgLens) e k c).map fun m' =>
        PKE.encResult (some m') := by
  have hq : 0 < P.q := by have := (DHImpl.valid_facts hv).2.1; omega
  have hαq := DHImpl.mem_support_expSampler hq hα
  have hcl : c.length ≤ (e.machine Cipher.Alg.enc).time := by
    rw [Cipher.enc, Glue.out1_eq_map _ _ rfl, PMF.mem_support_map_iff] at hc
    obtain ⟨we, hwe, rfl⟩ := hc
    exact (length_dec1_le we).trans (length_le_time_of_mem _ _ _ hwe)
  obtain ⟨wh₀, hw₀⟩ := run_pure_of_det (h.machine KDF.Alg.eval) (h.deterministic KDF.Alg.eval rfl)
    (encodeTuple [pwK P secK zLen, P.elt β, P.elt (β * α % P.q)])
  have hk' : k = StreamCipher.dec1 wh₀ := by
    rw [KDF.eval, Glue.out1_eq_map _ _ rfl, show KDF.paramsWord (ElGamal.kdfParams P secK zLen) =
      pwK P secK zLen from rfl, Nat.mul_comm α β, hw₀, PMF.pure_map, PMF.support_pure] at hk
    exact hk
  rw [PKE.dec, Glue.out1_eq_map _ _ rfl, machine_dec, show PKE.paramsWord p = pwE p from rfl,
    run_decM p secK secS zLen h e hv α β hαq c hcl, hw₀, PMF.pure_bind, PMF.map_comp, hk',
    Cipher.dec, Glue.out1_eq_map _ _ rfl, PMF.map_comp]
  congr 1
  funext wd
  simp [PRFMAC.dec1_encodeTuple_single, PKE.encResult]


/-- **The implementation has the ElGamal laws**, with `st = Schnorr.sc P` (`⌊log₂ q⌋ + 1` bits of
`α`). -/
theorem laws (hv : P.Valid) :
    ElGamal.Laws P p (ElGamal.kdfParams P secK zLen) h (ElGamal.cipherParams secS zLen p.msgLens) e
      (impl P p secK secS zLen t h e) (NumberKit.expSampler P.q t) (Schnorr.sc P) where
  keyGen := law_keyGen p secK secS zLen t h e hv
  enc := fun α _ m hm => law_enc p secK secS zLen t h e hv α m hm
  dec := fun α hα β _ k hk m _ c hc => law_dec p secK secS zLen t h e hv α hα β k hk m c hc

end Laws

/-! ### The cost -/

/-- The constant of a 42-tape stage. -/
def KM : ℕ := 8018 * 40000 ^ 4 + 1038 * 3 ^ 42 * 1300000 ^ 2

/-- **A stage costs at most `KM · X^4`** when its primitive counts and input bound are at most
`10000 X`. -/
theorem machCost {t' : ℕ} {setup core post : Prog 42} {A B : ℕ}
    (h : Shape t' setup core post A B) (hcs : core.size ≤ 62000) (n X : ℕ) (hX : 1 ≤ X)
    (hA : A ≤ 10000 * X) (hB : B ≤ 10000 * X) (hn : n ≤ 10000 * X) :
    (machB t' setup core post n).cost ≤ KM * X ^ 4 := by
  have c := mach_cost_le h hcs n (40000 * X) (1300000 * X) (by omega) (by omega)
  have p1 : (40000 * X) ^ 4 = 40000 ^ 4 * X ^ 4 := by ring
  have p2 : (1300000 * X) ^ 2 ≤ 1300000 ^ 2 * X ^ 4 := by
    rw [mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by norm_num))
  have q2 : 1038 * 3 ^ 42 * (1300000 * X) ^ 2 ≤ 1038 * 3 ^ 42 * (1300000 ^ 2 * X ^ 4) :=
    Nat.mul_le_mul_left _ p2
  rw [p1] at c
  unfold KM Machine.cost
  nlinarith

/-- **A sub-machine call costs at most `15923000 · X²`.** -/
theorem onFirstCost (M : Machine) (n X : ℕ) (hX : 1 ≤ X) (hM : M.cost ≤ X) (hn : n ≤ 400 * X) :
    (Carry.onFirst M n).cost ≤ 15923000 * X ^ 2 := by
  have h1 := Carry.cost_onFirst_le M n
  unfold Carry.onFirstFactor at h1
  have : (4 * n + 15921400) * M.cost ≤ (15923000 * X) * X :=
    Nat.mul_le_mul (by omega) hM
  nlinarith

theorem size_coreA : coreA.size ≤ 62000 := by
  simp only [coreA, Prog.size, Prog.size_map, (ModArith.bounds_mulModP 0).2.2,
    (ModArith.bounds_powModP 0).2.2]; omega
theorem size_coreB : coreB.size ≤ 62000 := by
  simp only [coreB, Prog.size_map, (ModArith.bounds_powModP 0).2.2]; omega
theorem size_coreT : coreT.size ≤ 62000 := by simp [coreT, size_nop]

section Cost

variable (P : DLog.ZpParams) (p : PKE.Params) (secK secS zLen t : ℕ) (h : Impl KDF.sig)
  (e : Impl Cipher.sig)

/-- The size parameter of the statement. -/
abbrev X : ℕ := ElGamal.sizeX P p secK secS zLen t h e

theorem len_pwE : (pwE p).length = 2 * p.secBits + 2 * (encFinset p.msgLens).length + 2 := by
  rw [pwE, PKE.paramsWord, len_tuple2]; simp [unary]

theorem len_pwK : (pwK P secK zLen).length = 2 * secK + 2 * zLen + 2 := by
  rw [pwK, KDF.paramsWord, len_tuple2]; simp [unary, ElGamal.kdfParams]

theorem len_pwC :
    (pwC p secS zLen).length = 2 * secS + 2 * zLen + 2 * (encFinset p.msgLens).length + 3 := by
  rw [pwC, Cipher.paramsWord, len_tuple3]; simp [unary, ElGamal.cipherParams]

theorem one_le_X : 1 ≤ X P p secK secS zLen t h e := ElGamal.one_le_sizeX _ _ _ _ _ _ _ _

theorem Nb_le : Nb P p secK secS zLen h e ≤ 50 * X P p secK secS zLen t h e := by
  have h1 := len_pwE p
  have h2 := len_pwK P secK zLen
  have h3 := len_pwC p secS zLen
  have hH : (h.machine KDF.Alg.eval).time ≤ KDF.cost h := by unfold KDF.cost; omega
  have hE : (e.machine Cipher.Alg.enc).time + (e.machine Cipher.Alg.dec).time ≤ Cipher.cost e := by
    unfold Cipher.cost; omega
  simp only [Nb, X, ElGamal.sizeX]
  omega


variable {P}

theorem sizes (hv : P.Valid) :
    P.width + t + (pwE p).length + (pwK P secK zLen).length + (pwC p secS zLen).length +
      Sw P + Nb P p secK secS zLen h e ≤ 100 * X P p secK secS zLen t h e := by
  have h1 := len_pwE p
  have h2 := len_pwK P secK zLen
  have h3 := len_pwC p secS zLen
  have h4 := Nb_le P p secK secS zLen t h e
  have h5 := Sw_le hv
  simp only [X, ElGamal.sizeX] at h4 ⊢
  omega

theorem cost_machG (hv : P.Valid) : (machG P t).cost ≤ KM * X P p secK secS zLen t h e ^ 4 := by
  have hs := sizes p secK secS zLen t h e hv
  have hX1 := one_le_X P p secK secS zLen t h e
  have hNb := Nb_le P p secK secS zLen t h e
  refine machCost (shapeG P t) size_coreP1 0 _ (one_le_X P p secK secS zLen t h e) ?_ ?_ (by omega)
  · simp only [AG, pcount_setupC]; omega
  · simp only [BG, postP1, pcount, pcount_outG]; omega

theorem cost_machA (hv : P.Valid) :
    (machA P p secK secS zLen t h e).cost ≤ KM * X P p secK secS zLen t h e ^ 4 := by
  have hs := sizes p secK secS zLen t h e hv
  have hX1 := one_le_X P p secK secS zLen t h e
  have hNb := Nb_le P p secK secS zLen t h e
  refine machCost (shapeA P p secK zLen t _) size_coreA _ _ (one_le_X P p secK secS zLen t h e)
    ?_ ?_ (by simp only [nn]; omega)
  · simp only [AA, setupA, pcount, pcount_setupC, DHM.pcount_dropN, pcount_rd,
      List.length_singleton]; omega
  · simp only [BA, postA, pcount, pcount_outG, DHM.pcount_emitW, pcount_moveN, LH,
      Prog.length_frame]; omega

theorem cost_machB0 (hv : P.Valid) :
    (machB0 P p secK secS zLen h e).cost ≤ KM * X P p secK secS zLen t h e ^ 4 := by
  have hs := sizes p secK secS zLen t h e hv
  have hX1 := one_le_X P p secK secS zLen t h e
  have hNb := Nb_le P p secK secS zLen t h e
  refine machCost (shapeB P p secK zLen _) size_coreB _ _ (one_le_X P p secK secS zLen t h e)
    ?_ ?_ (by simp only [nn]; omega)
  · simp only [AB, setupB, pcount, pcount_setupC, DHM.pcount_dropN, pcount_rd, pcount_rdN,
      DHM.pcount_unframeN, DHM.pcount_emitW, List.length_singleton, pad, List.length_replicate,
      DHImpl.W]; omega
  · simp only [BB, postB, pcount, pcount_outG, DHM.pcount_emitW, pcount_moveN, LH,
      Prog.length_frame]; omega

theorem cost_machK (hv : P.Valid) :
    (machK P p secK secS zLen h e).cost ≤ KM * X P p secK secS zLen t h e ^ 4 := by
  have hs := sizes p secK secS zLen t h e hv
  have hX1 := one_le_X P p secK secS zLen t h e
  have hNb := Nb_le P p secK secS zLen t h e
  refine machCost (shapeK _ _ _) size_coreT _ _ (one_le_X P p secK secS zLen t h e)
    ?_ ?_ (by simp only [nn]; omega)
  · simp only [setupK, setupZ, pcount, pcount_rdN, pcount_dec1P]; omega
  · simp only [postK, pcount, DHM.pcount_emitW, pcount_frmN, pcount_moveN, nn,
      Prog.length_frame]; omega

theorem cost_machZE (hv : P.Valid) :
    (machZE P p secK secS zLen h e).cost ≤ KM * X P p secK secS zLen t h e ^ 4 := by
  have hs := sizes p secK secS zLen t h e hv
  have hX1 := one_le_X P p secK secS zLen t h e
  have hNb := Nb_le P p secK secS zLen t h e
  refine machCost (shapeZE _ _) size_coreT _ _ (one_le_X P p secK secS zLen t h e)
    ?_ ?_ (by simp only [nn]; omega)
  · simp only [setupZ, pcount, pcount_rdN, pcount_dec1P]; omega
  · simp only [postZE, pcount, pcount_frmN, pcount_moveN, nn]; omega

theorem cost_machZD (hv : P.Valid) :
    (machZD P p secK secS zLen h e).cost ≤ KM * X P p secK secS zLen t h e ^ 4 := by
  have hs := sizes p secK secS zLen t h e hv
  have hX1 := one_le_X P p secK secS zLen t h e
  have hNb := Nb_le P p secK secS zLen t h e
  refine machCost (shapeZD _ _) size_coreT _ _ (one_le_X P p secK secS zLen t h e)
    ?_ ?_ (by simp only [nn]; omega)
  · simp only [setupZ, pcount, pcount_rdN, pcount_dec1P]; omega
  · simp only [postZD, pcount, DHM.pcount_emitW, pcount_frmN, pcount_moveN, nn,
      List.length_singleton]; omega


/-- The constant of `E` and `D`. -/
def KE : ℕ := 500000 ^ 4 * KM ^ 3 * 15923000 ^ 2

/-- Four sequential compositions of five stages of costs `X^4, X^2, X^4, X^2, X^4`. -/
theorem chainCost (M₁ M₂ M₃ M₄ M₅ : Machine) (X : ℕ) (h₁ : M₁.cost ≤ KM * X ^ 4)
    (h₂ : M₂.cost ≤ 15923000 * X ^ 2) (h₃ : M₃.cost ≤ KM * X ^ 4)
    (h₄ : M₄.cost ≤ 15923000 * X ^ 2) (h₅ : M₅.cost ≤ KM * X ^ 4) :
    (M₁.andThenLin (M₂.andThenLin (M₃.andThenLin (M₄.andThenLin M₅)))).cost ≤ KE * X ^ 16 := by
  have c4 : (M₄.andThenLin M₅).cost ≤ 500000 * (15923000 * X ^ 2) * (KM * X ^ 4) :=
    (Machine.cost_andThenLin_le_mul M₄ M₅).trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ h₄) h₅)
  have c3 : (M₃.andThenLin (M₄.andThenLin M₅)).cost ≤
      500000 * (KM * X ^ 4) * (500000 * (15923000 * X ^ 2) * (KM * X ^ 4)) :=
    (Machine.cost_andThenLin_le_mul _ _).trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ h₃) c4)
  have c2 : (M₂.andThenLin (M₃.andThenLin (M₄.andThenLin M₅))).cost ≤
      500000 * (15923000 * X ^ 2) *
        (500000 * (KM * X ^ 4) * (500000 * (15923000 * X ^ 2) * (KM * X ^ 4))) :=
    (Machine.cost_andThenLin_le_mul _ _).trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ h₂) c3)
  have c1 := (Machine.cost_andThenLin_le_mul M₁ (M₂.andThenLin (M₃.andThenLin (M₄.andThenLin M₅)))).trans
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ h₁) c2)
  refine c1.trans (le_of_eq ?_)
  unfold KE; ring

theorem cost_encM (hv : P.Valid) :
    (encM P p secK secS zLen t h e).cost ≤ KE * X P p secK secS zLen t h e ^ 16 := by
  have hX1 := one_le_X P p secK secS zLen t h e
  have hNb := Nb_le P p secK secS zLen t h e
  have hH : (h.machine KDF.Alg.eval).cost ≤ X P p secK secS zLen t h e := by
    simp only [X, ElGamal.sizeX, Machine.cost]; unfold KDF.cost; omega
  have hE : (e.machine Cipher.Alg.enc).cost ≤ X P p secK secS zLen t h e := by
    simp only [X, ElGamal.sizeX, Machine.cost]; unfold Cipher.cost; omega
  exact chainCost _ _ _ _ _ _ (cost_machA p secK secS zLen t h e hv)
    (onFirstCost _ _ _ hX1 hH (by simp only [nn]; omega)) (cost_machK p secK secS zLen t h e hv)
    (onFirstCost _ _ _ hX1 hE (by simp only [nn]; omega)) (cost_machZE p secK secS zLen t h e hv)

theorem cost_decM (hv : P.Valid) :
    (decM P p secK secS zLen h e).cost ≤ KE * X P p secK secS zLen t h e ^ 16 := by
  have hX1 := one_le_X P p secK secS zLen t h e
  have hNb := Nb_le P p secK secS zLen t h e
  have hH : (h.machine KDF.Alg.eval).cost ≤ X P p secK secS zLen t h e := by
    simp only [X, ElGamal.sizeX, Machine.cost]; unfold KDF.cost; omega
  have hD : (e.machine Cipher.Alg.dec).cost ≤ X P p secK secS zLen t h e := by
    simp only [X, ElGamal.sizeX, Machine.cost]; unfold Cipher.cost; omega
  exact chainCost _ _ _ _ _ _ (cost_machB0 p secK secS zLen t h e hv)
    (onFirstCost _ _ _ hX1 hH (by simp only [nn]; omega)) (cost_machK p secK secS zLen t h e hv)
    (onFirstCost _ _ _ hX1 hD (by simp only [nn]; omega)) (cost_machZD p secK secS zLen t h e hv)

/-- The constant of the cost bound. -/
def costC : ℕ := KM + 2 * KE

/-- **The cost of the implementation** is at most `costC · X^16`. -/
theorem cost_le (hv : P.Valid) :
    PKE.cost (impl P p secK secS zLen t h e) ≤ costC * X P p secK secS zLen t h e ^ 16 := by
  have hX1 := one_le_X P p secK secS zLen t h e
  have cG := cost_machG p secK secS zLen t h e hv
  have cE := cost_encM p secK secS zLen t h e hv
  have cD := cost_decM p secK secS zLen t h e hv
  have hG : (impl P p secK secS zLen t h e).machine PKE.Alg.keyGen = machG P t := by
    simp [impl]
  have e4 : X P p secK secS zLen t h e ^ 4 ≤ X P p secK secS zLen t h e ^ 16 :=
    Nat.pow_le_pow_right hX1 (by norm_num)
  have cG' : (machG P t).cost ≤ KM * X P p secK secS zLen t h e ^ 16 :=
    cG.trans (Nat.mul_le_mul_left _ e4)
  unfold PKE.cost
  rw [hG, machine_enc, machine_dec]
  simp only [Machine.cost] at cG' cE cD
  unfold costC
  nlinarith

end Cost

end ElG

/-- **`Foundations.ElGamal.machines_exist`**, proved: explicit machines with the ElGamal laws
(`ElG.laws`) and cost at most `costC · sizeX^16` (`ElG.cost_le`). -/
theorem machines_exist :
    ∃ C d : ℕ, ∀ (P : DLog.ZpParams) (p : PKE.Params) (secK secS zLen t : ℕ)
      (h : Impl KDF.sig) (e : Impl Cipher.sig), P.Valid →
      ∃ (impl : Impl PKE.sig) (st : ℕ → List Bool),
        ElGamal.Laws P p (ElGamal.kdfParams P secK zLen) h
          (ElGamal.cipherParams secS zLen p.msgLens) e impl (NumberKit.expSampler P.q t) st ∧
        PKE.cost impl ≤ C * ElGamal.sizeX P p secK secS zLen t h e ^ d :=
  ⟨ElG.costC, 16, fun P p secK secS zLen t h e hv =>
    ⟨ElG.impl P p secK secS zLen t h e, Schnorr.sc P, ElG.laws p secK secS zLen t h e hv,
      ElG.cost_le p secK secS zLen t h e hv⟩⟩

end Foundations.ElGamalM
