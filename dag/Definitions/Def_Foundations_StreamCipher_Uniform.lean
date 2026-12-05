import Definitions.Def_Foundations_StreamCipher_Handler
import Definitions.Def_Foundations_StreamCipher_Post

/-!
# A uniform polynomial bound on the reduction factor of the stream-cipher reduction

`Def_Foundations_StreamCipher_Reduction` proves Theorem 3.1 (Boneh–Shoup v0.6, p. 51) under the
condition `2^(λ+2) · (redFactor K P false + redFactor K P true) ≤ 2^λ'` for any handler kit `K` and
post-processor kit `P`. The kit `handlerKit λ λ' ℓ L` of `Def_Foundations_StreamCipher_Handler` is
explicit (compiled tape programs). Here its reduction factor is bounded by a polynomial of a
**fixed** degree with a **fixed** constant in `X = λ + λ' + ℓ + L + 1`:

  `redFactor (handlerKit λ λ' ℓ L) postKit b ≤ redK · X ^ redD` for all `λ λ' ℓ L b`

(`redFactor_handlerKit_le`), with `redK, redD` numerals defined below that do not depend on any
parameter.

* `G2 p a b`: the global bounds of a tape program are quadratic (`timeBound p L ≤ a (L+1)²`) and
  linear (`lenBound p L ≤ b (L+1)`); it composes (`G2.seq`, `G2.ifBit`, `G2.map`), loop-free
  programs and loops with a loop-free body have it (`g2_loopFree`, `g2_loop`).
* `restA`: the fixed program `restP b` (the framed rest of the handler) has `G2`, so the constant
  part `hA N S b` of the handler's halting bound is at most `restA · (N + S + 1)²` plus a
  quadratic in `N`, `S`.
* `size_handlerP_le`: the handler program has at most `150 N + restS` states (`N = 4L+2`).
* `length_cipherPw_le`, `stBound_le`: the parameter words are polynomial in `X`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Foundations.StreamCipher.Uniform

open SigabaNeo SigabaNeo.Tape SigabaNeo.Inline Cslib

/-! ### Global quadratic bounds of tape programs -/

section G2

variable {k : ℕ}

/-- **Quadratic time, linear length** for the global bounds of a tape program. -/
def G2 (p : Prog k) (a b : ℕ) : Prop :=
  ∀ L, Prog.timeBound p L ≤ a * (L + 1) ^ 2 ∧ Prog.lenBound p L ≤ b * (L + 1)

theorem G2.seq {p q : Prog k} {a b a' b' : ℕ} (hp : G2 p a b) (hq : G2 q a' b') :
    G2 (.seq p q) (a + a' * (b + 1) ^ 2) (b' * (b + 1)) := by
  intro L
  obtain ⟨h1, h2⟩ := hp L
  obtain ⟨h3, h4⟩ := hq (Prog.lenBound p L)
  have e : Prog.lenBound p L + 1 ≤ (b + 1) * (L + 1) := by nlinarith
  refine ⟨?_, ?_⟩
  · show Prog.timeBound p L + Prog.timeBound q (Prog.lenBound p L) ≤ _
    have : (Prog.lenBound p L + 1) ^ 2 ≤ ((b + 1) * (L + 1)) ^ 2 := Nat.pow_le_pow_left e 2
    have : a' * (Prog.lenBound p L + 1) ^ 2 ≤ a' * ((b + 1) * (L + 1)) ^ 2 :=
      Nat.mul_le_mul_left _ this
    nlinarith
  · show Prog.lenBound q (Prog.lenBound p L) ≤ _
    have := Nat.mul_le_mul_left b' e
    nlinarith

theorem G2.mono {p : Prog k} {a b a' b' : ℕ} (h : G2 p a b) (ha : a ≤ a') (hb : b ≤ b') :
    G2 p a' b' := fun L =>
  ⟨(h L).1.trans (Nat.mul_le_mul_right _ ha), (h L).2.trans (Nat.mul_le_mul_right _ hb)⟩

theorem G2.ifBit {i : Fin k} {p q : Prog k} {a b a' b' : ℕ} (hp : G2 p a b) (hq : G2 q a' b') :
    G2 (.ifBit i p q) (a + a' + 1) (b + b') := by
  intro L
  obtain ⟨h1, h2⟩ := hp L
  obtain ⟨h3, h4⟩ := hq L
  have h5 : 1 ≤ (L + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  refine ⟨?_, ?_⟩
  · show max _ _ + 1 ≤ _
    have := max_le_add_of_nonneg (Nat.zero_le (Prog.timeBound p L))
      (Nat.zero_le (Prog.timeBound q L))
    nlinarith
  · show max _ _ ≤ _
    have := max_le_add_of_nonneg (Nat.zero_le (Prog.lenBound p L))
      (Nat.zero_le (Prog.lenBound q L))
    nlinarith

theorem G2.map {n : ℕ} (u : Fin n → Fin k) {p : Prog n} {a b : ℕ} (h : G2 p a b) :
    G2 (Prog.map u p) a b := fun L => by
  rw [Prog.timeBound_map u p L, Prog.lenBound_map u p L]
  exact h L

theorem g2_loopFree (p : Prog k) (hp : p.LoopFree) :
    G2 p (Prog.pcount p * (2 * Prog.pcount p + 5)) (Prog.pcount p + 1) := by
  intro L
  have h1 := Prog.timeBound_le_pcount p hp L
  have h2 := Prog.lenBound_le_pcount p hp L
  set P := Prog.pcount p
  refine ⟨h1.trans ?_, h2.trans (by nlinarith)⟩
  have h3 : L + 1 ≤ (L + 1) ^ 2 := by nlinarith
  have : 2 * (L + P) + 5 ≤ (2 * P + 5) * (L + 1) ^ 2 := by nlinarith
  calc P * (2 * (L + P) + 5) ≤ P * ((2 * P + 5) * (L + 1) ^ 2) := Nat.mul_le_mul_left _ this
    _ = _ := by ring

theorem iterate_le_add (f : ℕ → ℕ) (g : ℕ) (hf : ∀ x, f x ≤ x + g) (L : ℕ) :
    ∀ j, f^[j] L ≤ L + g * j
  | 0 => by simp
  | j + 1 => by
    rw [Function.iterate_succ_apply']
    have := iterate_le_add f g hf L j
    have := hf (f^[j] L)
    rw [Nat.mul_succ]; omega

/-- **A loop with a loop-free body** has quadratic time and linear length. -/
theorem g2_loop (i : Fin k) (body : Prog k) (hb : body.LoopFree) :
    G2 (.loop i body)
      (2 * (1 + Prog.pcount body) + 6 + Prog.pcount body * (2 * Prog.pcount body + 5) *
        (Prog.pcount body + 2)) (Prog.pcount body + 1) := by
  intro L
  set P := Prog.pcount body
  have hl : ∀ x, Prog.lenBound body x ≤ x + P := Prog.lenBound_le_pcount body hb
  have ht : ∀ x, Prog.timeBound body x ≤ P * (2 * (x + P) + 5) := Prog.timeBound_le_pcount body hb
  have hit : ∀ j, j ≤ L → (Prog.lenBound body)^[j] L ≤ L + P * L := fun j hj =>
    (iterate_le_add _ P hl L j).trans (by have := Nat.mul_le_mul_left P hj; omega)
  refine ⟨?_, ?_⟩
  · show L * ((Finset.range L).sup (fun j => Prog.roundTime (Prog.timeBound body)
      ((Prog.lenBound body)^[j] L)) + 1) + 2 ≤ _
    have hR : (Finset.range L).sup (fun j => Prog.roundTime (Prog.timeBound body)
        ((Prog.lenBound body)^[j] L)) ≤
        2 * (L + P * L) + 3 + P * (2 * (L + P * L + P) + 5) := by
      refine Finset.sup_le fun j hj => ?_
      have hj' := hit j (Finset.mem_range.mp hj).le
      unfold Prog.roundTime
      have := ht ((Prog.lenBound body)^[j] L)
      have : P * (2 * ((Prog.lenBound body)^[j] L + P) + 5) ≤ P * (2 * (L + P * L + P) + 5) :=
        Nat.mul_le_mul_left _ (by omega)
      omega
    have h2 : L * (2 * (L + P * L) + 3 + P * (2 * (L + P * L + P) + 5) + 1) + 2 ≤
        (2 * (1 + P) + 6 + P * (2 * P + 5) * (P + 2)) * (L + 1) ^ 2 := by
      have e1 : P * (2 * (L + P * L + P) + 5) ≤ P * (2 * P + 5) * (P + 2) * (L + 1) := by
        have : 2 * (L + P * L + P) + 5 ≤ (2 * P + 5) * (P + 2) * (L + 1) := by nlinarith
        calc P * (2 * (L + P * L + P) + 5) ≤ P * ((2 * P + 5) * (P + 2) * (L + 1)) :=
              Nat.mul_le_mul_left _ this
          _ = _ := by ring
      have e2 : L * (P * (2 * (L + P * L + P) + 5)) ≤ L * (P * (2 * P + 5) * (P + 2) * (L + 1)) :=
        Nat.mul_le_mul_left _ e1
      nlinarith
    calc _ ≤ L * (2 * (L + P * L) + 3 + P * (2 * (L + P * L + P) + 5) + 1) + 2 := by
          have := Nat.mul_le_mul_left L (Nat.add_le_add_right hR 1); omega
      _ ≤ _ := h2
  · show Prog.iterMax (Prog.lenBound body) L ≤ _
    refine Finset.sup_le fun j hj => ?_
    have := hit j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    nlinarith

/-! ### Existential forms, for assembling fixed programs -/

theorem ex_prim (q : Prim k) : ∃ a b, G2 (.prim q) a b := ⟨_, _, g2_loopFree _ trivial⟩

theorem ex_seq {p q : Prog k} (hp : ∃ a b, G2 p a b) (hq : ∃ a b, G2 q a b) :
    ∃ a b, G2 (.seq p q) a b := by
  obtain ⟨a, b, h⟩ := hp; obtain ⟨a', b', h'⟩ := hq; exact ⟨_, _, h.seq h'⟩

theorem ex_ifBit {i : Fin k} {p q : Prog k} (hp : ∃ a b, G2 p a b) (hq : ∃ a b, G2 q a b) :
    ∃ a b, G2 (.ifBit i p q) a b := by
  obtain ⟨a, b, h⟩ := hp; obtain ⟨a', b', h'⟩ := hq; exact ⟨_, _, h.ifBit h'⟩

theorem ex_map {n : ℕ} (u : Fin n → Fin k) {p : Prog n} (hp : ∃ a b, G2 p a b) :
    ∃ a b, G2 (Prog.map u p) a b := by
  obtain ⟨a, b, h⟩ := hp; exact ⟨_, _, h.map u⟩

theorem ex_loop (i : Fin k) (body : Prog k) (hb : body.LoopFree) :
    ∃ a b, G2 (.loop i body) a b := ⟨_, _, g2_loop i body hb⟩

end G2

/-! ### The fixed part of the handler -/

theorem ex_unfrP : ∃ a b, G2 Prog.unfrP a b := by
  unfold Prog.unfrP
  refine ex_seq (ex_prim _) (ex_seq (ex_loop _ _ ?_) (ex_prim _))
  simp [Prog.unfrBody, Prog.LoopFree]

theorem ex_fapP (r a : Fin 15) : ∃ x y, G2 (Handler.fapP r a) x y := by
  simp only [Handler.fapP, XProg.frameApP, XProg.forN, XProg.flat]
  refine ex_seq (ex_prim _) (ex_seq (ex_seq (ex_prim _) (ex_loop _ _ ?_))
    (ex_seq (ex_prim _) (ex_prim _)))
  simp [Prog.LoopFree]

theorem ex_parseP (src dst : Fin 15) : ∃ a b, G2 (Handler.parseP src dst) a b :=
  ex_seq (ex_map _ ex_unfrP) (ex_seq (ex_prim _) (ex_prim _))

theorem ex_clearsP (i : Fin 15) : ∀ js, ∃ a b, G2 (Handler.clearsP i js) a b
  | [] => ex_prim _
  | j :: js => ex_seq (ex_prim _) (ex_clearsP j js)

theorem ex_restP (b : Bool) : ∃ x y, G2 (Handler.restP b) x y := by
  unfold Handler.restP Handler.frontP Handler.ansP Handler.skipP Handler.cleanP
  refine ex_seq ?_ (ex_seq (ex_ifBit (ex_ifBit ?_ (ex_prim _)) (ex_prim _)) (ex_clearsP _ _))
  · refine ex_seq (ex_prim _) (ex_seq (ex_parseP _ _) (ex_seq (ex_parseP _ _) (ex_seq (ex_fapP _ _)
      (ex_seq (ex_fapP _ _) (ex_seq (ex_prim _) (ex_seq (ex_prim _) (ex_seq (ex_prim _)
      (ex_seq (ex_prim _) (ex_seq (ex_prim _) (ex_prim _))))))))))
  · exact ex_seq (ex_parseP _ _) (ex_seq (ex_parseP _ _) (ex_seq (ex_prim _) (ex_prim _)))

/-- The quadratic constant of the fixed program `restP` (both bits). -/
noncomputable def restA : ℕ :=
  Classical.choose (ex_restP false) + Classical.choose (ex_restP true)

theorem timeBoundT_restP_le (b : Bool) (M : ℕ) :
    Prog.timeBoundT (Handler.restP b) (fun _ => M) ≤ restA * (M + 1) ^ 2 := by
  have hT := Prog.timeBoundT_const_le (Handler.restP b) M
  have key : ∀ c, (∃ y, G2 (Handler.restP c) (Classical.choose (ex_restP c)) y) :=
    fun c => Classical.choose_spec (ex_restP c)
  obtain ⟨y, hy⟩ := key b
  refine hT.trans ((hy M).1.trans (Nat.mul_le_mul_right _ ?_))
  unfold restA
  cases b <;> omega

/-! ### The constant part of the handler's halting bound -/

theorem hA_le (N S : ℕ) (b : Bool) :
    Handler.hA N S b ≤ (restA + 120) * (N + S + 1) ^ 2 := by
  have h := timeBoundT_restP_le b (N + S)
  unfold Handler.hA
  generalize Prog.timeBoundT (Handler.restP b) (fun _ => N + S) = T at h ⊢
  have hX : N ≤ N + S + 1 := by omega
  have hY : S ≤ N + S + 1 := by omega
  have h1 : 1 ≤ N + S + 1 := by omega
  generalize N + S + 1 = X at *
  have h2 : N * N ≤ X * X := Nat.mul_le_mul hX hX
  have h3 : X ≤ X ^ 2 := by nlinarith
  have e : (2 * N + 1) * (2 * N + 7) = 4 * (N * N) + 16 * N + 7 := by ring
  rw [e]
  have : restA * X ^ 2 + 120 * X ^ 2 = (restA + 120) * X ^ 2 := by ring
  nlinarith

/-! ### The number of states of the handler program -/

theorem size_prim_le {k : ℕ} (q : Prim k) : (Prog.prim q).size ≤ 60 := by
  have := Prog.pad_le' q
  show (3 + 2 * q.pad) * 12 ≤ 60
  omega

theorem size_tailsP_le {k : ℕ} (i : Fin k) : ∀ n, (Prog.tailsP i n).size ≤ 60 * (n + 1)
  | 0 => size_prim_le _
  | n + 1 => by
    have h1 := size_prim_le (k := k) (.tail i)
    have h2 := size_tailsP_le i n
    show (Prog.prim _).size + (Prog.tailsP i n).size ≤ _
    omega

theorem size_copyN_le : ∀ n, (Handler.copyN n).size ≤ 120 * n + 60
  | 0 => size_prim_le _
  | n + 1 => by
    have h1 := size_prim_le (k := 5) (.pop 1 2)
    have h2 := size_prim_le (k := 5) (.snocHead 3 2)
    have h3 := size_copyN_le n
    show (Prog.prim _).size + ((Prog.prim _).size + (Handler.copyN n).size) ≤ _
    omega

/-- The number of states of the fixed program `restP` (both bits). -/
def restS : ℕ := (Handler.restP false).size + (Handler.restP true).size

theorem size_handlerP_le (N : ℕ) (b : Bool) :
    (Handler.handlerP N b).size ≤ 200 * (N + 1) + 1000 + restS := by
  have hr : (Handler.restP b).size ≤ restS := by unfold restS; cases b <;> omega
  have ht := size_tailsP_le (k := 3) 2 N
  have hc := size_copyN_le N
  simp only [Handler.handlerP, XProg.size, Prog.leP, Handler.copyP, Prog.size]
  have := size_prim_le (k := 3) (.clear 1)
  have := size_prim_le (k := 3) (.copy 2 0)
  have := size_prim_le (k := 3) (.snoc 1 true)
  have := size_prim_le (k := 3) (.copy 1 1)
  have := size_prim_le (k := 3) (.clear 2)
  have := size_prim_le (k := 5) (.clear 4)
  have := size_prim_le (k := 5) (.copy 1 0)
  have := size_prim_le (k := 5) (.clear 1)
  have := size_prim_le (k := 5) (.clear 2)
  have := size_prim_le (k := 20) (.clear 17)
  have := size_prim_le (k := 20) (.clear 16)
  simp only [Prog.size] at *
  omega

/-! ### The parameter words -/

theorem len_three (a b c : List Bool) :
    (encodeTuple [a, b, c]).length = 2 * a.length + 2 * b.length + 2 * c.length + 3 := by
  simp only [Prog.encodeTuple_cons, Prog.encodeTuple_nil, List.length_append, Prog.length_frame,
    List.length_nil]
  ring

theorem length_encodeTuple_le (B : ℕ) : ∀ xs : List (List Bool), (∀ x ∈ xs, x.length ≤ B) →
    (encodeTuple xs).length ≤ xs.length * (2 * B + 1)
  | [], _ => by simp [Prog.encodeTuple_nil]
  | x :: xs, h => by
    rw [Prog.encodeTuple_cons, List.length_append, Prog.length_frame, List.length_cons]
    have h1 := h x (by simp)
    have h2 := length_encodeTuple_le B xs (fun y hy => h y (by simp [hy]))
    nlinarith

theorem length_encFinset_range_le (L : ℕ) :
    (encFinset (Finset.range (L + 1))).length ≤ (L + 1) * (2 * L + 1) := by
  unfold encFinset
  have h := length_encodeTuple_le L (((Finset.range (L + 1)).sort (· ≤ ·)).map unary) (by
    intro x hx
    simp only [List.mem_map, Finset.mem_sort, Finset.mem_range] at hx
    obtain ⟨a, ha, rfl⟩ := hx
    simp only [unary, List.length_replicate]; omega)
  simpa [Finset.length_sort] using h

theorem length_cipherPw_le (secBits seedLen outLen : ℕ) :
    (Cipher.paramsWord (params secBits seedLen outLen)).length ≤
      5 * (secBits + seedLen + outLen + 1) ^ 2 := by
  have h := length_encFinset_range_le outLen
  simp only [Cipher.paramsWord, params, len_three, unary, List.length_replicate]
  nlinarith

theorem stBound_eq (secBits' seedLen outLen : ℕ) :
    stBound (prgParams secBits' seedLen outLen) = 4 * secBits' + 4 * seedLen + 6 * outLen + 8 := by
  simp only [stBound, length_challengeWord, PRG.paramsWord, prgParams, len_three,
    unary, List.length_replicate]
  ring

/-! ### The uniform bound -/

/-- The linear constant of the state count `Z` of the inlined handler. -/
def zC : ℕ := 2010 + restS

/-- The quadratic constant of `linDescFactor` of the handler routines. -/
def linK : ℕ := 360 * 3 ^ 21 * (zC + 4) * (zC + 98)

/-- The constant of the factor of the inlined machine (degree `6`). -/
noncomputable def inlK : ℕ := 560 * linK + 338 * (restA + 120) + 124

/-- The shape of the constant of the reduction factor, in the post-processor's description length
`D` and the constant `I` of the inlined machine. -/
def redKf (D I : ℕ) : ℕ := (498960 * D + 11) * I + 1400

/-- **The constant of the reduction factor**: a fixed number, independent of every parameter.
(It is stated through `redKf` so that no kernel check ever evaluates the numeral `postDescLen`.) -/
noncomputable def redK : ℕ := redKf postDescLen inlK

theorem redK_eq : redK = redKf postDescLen inlK := rfl

/-- **The degree of the reduction factor** in `X = λ + λ' + ℓ + L + 1`. -/
def redD : ℕ := 6

theorem size_le_self (n : ℕ) : Nat.size n ≤ n :=
  Nat.size_le.mpr (Nat.lt_two_pow_self)

theorem pow_mono_X {X : ℕ} (hX : 1 ≤ X) {i j : ℕ} (h : i ≤ j) : X ^ i ≤ X ^ j :=
  Nat.pow_le_pow_right hX h

variable (secBits secBits' seedLen outLen : ℕ)

theorem linDescFactor_le (b : Bool) :
    linDescFactor ((handlerKit secBits secBits' seedLen outLen).H b) ≤
      linK * (secBits + secBits' + seedLen + outLen + 1) ^ 2 := by
  set X := secBits + secBits' + seedLen + outLen + 1
  have hX : 1 ≤ X := by omega
  have hs := size_handlerP_le (Handler.guard outLen) b
  have hst : ∀ o, ((handlerKit secBits secBits' seedLen outLen).H b o).states =
      (Handler.handlerP (Handler.guard outLen) b).size := fun o =>
    XProg.card_state (Handler.handlerP (Handler.guard outLen) b)
  unfold linDescFactor
  simp only [hst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul]
  set Z := 1 + (9 + (Handler.handlerP (Handler.guard outLen) b).size)
  have hZ : Z ≤ zC * X := by
    have : Handler.guard outLen ≤ 4 * X := by unfold Handler.guard; omega
    unfold zC; simp only [Z]; nlinarith
  have hsz := size_le_self Z
  have h1 : Z + 4 ≤ (zC + 4) * X := by nlinarith
  have h2 : 4 * (2 * 1 + 2 + 17) + 14 + Nat.size Z ≤ (zC + 98) * X := by nlinarith
  calc 360 * 3 ^ (2 * 1 + 2 + 17) * (Z + 4) * (4 * (2 * 1 + 2 + 17) + 14 + Nat.size Z)
      ≤ 360 * 3 ^ 21 * ((zC + 4) * X) * ((zC + 98) * X) := by gcongr
    _ = _ := by unfold linK; ring

theorem fixFactor_le :
    SigabaNeo.fixFactor (Cipher.paramsWord (params secBits seedLen outLen)).length ≤
      56 * (secBits + secBits' + seedLen + outLen + 1) ^ 4 := by
  set X := secBits + secBits' + seedLen + outLen + 1
  have hX : 1 ≤ X := by omega
  have hw := length_cipherPw_le secBits seedLen outLen
  have hw' : (Cipher.paramsWord (params secBits seedLen outLen)).length ≤ 5 * X ^ 2 :=
    hw.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2))
  generalize (Cipher.paramsWord (params secBits seedLen outLen)).length = w at hw'
  unfold SigabaNeo.fixFactor
  have hs := size_le_self (w + 2)
  have hX2 : 1 ≤ X ^ 2 := Nat.one_le_pow _ _ hX
  have e1 : w + 2 ≤ 7 * X ^ 2 := by omega
  have e2 : Nat.size (w + 2) + 1 ≤ 8 * X ^ 2 := by omega
  calc (w + 2) * (Nat.size (w + 2) + 1) ≤ (7 * X ^ 2) * (8 * X ^ 2) := Nat.mul_le_mul e1 e2
    _ = 56 * X ^ 4 := by ring

theorem inlFactor_le (b : Bool) :
    inlFactor (handlerKit secBits secBits' seedLen outLen) b ≤
      inlK * (secBits + secBits' + seedLen + outLen + 1) ^ 6 := by
  have hl := linDescFactor_le secBits secBits' seedLen outLen b
  have hf := fixFactor_le secBits secBits' seedLen outLen
  have hS := stBound_eq secBits' seedLen outLen
  set X := secBits + secBits' + seedLen + outLen + 1 with hXd
  have hX : 1 ≤ X := by omega
  have hq0 : (handlerKit secBits secBits' seedLen outLen).q₀ ≤ 338 * (restA + 120) * X ^ 2 := by
    show Handler.kitQ₀ secBits' seedLen outLen ≤ _
    unfold Handler.kitQ₀
    have hN : Handler.guard outLen + stBound (prgParams secBits' seedLen outLen) + 1 ≤ 13 * X := by
      unfold Handler.guard; omega
    have hp : (Handler.guard outLen + stBound (prgParams secBits' seedLen outLen) + 1) ^ 2 ≤
        169 * X ^ 2 := by
      calc _ ≤ (13 * X) ^ 2 := Nat.pow_le_pow_left hN 2
        _ = 169 * X ^ 2 := by ring
    have a1 := hA_le (Handler.guard outLen) (stBound (prgParams secBits' seedLen outLen)) false
    have a2 := hA_le (Handler.guard outLen) (stBound (prgParams secBits' seedLen outLen)) true
    calc _ ≤ (restA + 120) * (Handler.guard outLen + stBound (prgParams secBits' seedLen outLen)
            + 1) ^ 2 + (restA + 120) * (Handler.guard outLen +
            stBound (prgParams secBits' seedLen outLen) + 1) ^ 2 := Nat.add_le_add a1 a2
      _ ≤ (restA + 120) * (169 * X ^ 2) + (restA + 120) * (169 * X ^ 2) := by gcongr <;> exact hp
      _ = 338 * (restA + 120) * X ^ 2 := by ring
  have hq1 : (handlerKit secBits secBits' seedLen outLen).q₁ ≤ 48 * X := by
    show Handler.kitQ₁ outLen ≤ _
    unfold Handler.kitQ₁ Handler.guard; omega
  have hX2 : X ≤ X ^ 2 := by nlinarith
  have h26 : X ^ 2 ≤ X ^ 6 := pow_mono_X hX (by norm_num)
  have h46 : X ^ 4 ≤ X ^ 6 := pow_mono_X hX (by norm_num)
  have hlf : linDescFactor ((handlerKit secBits secBits' seedLen outLen).H b) *
      SigabaNeo.fixFactor (Cipher.paramsWord (params secBits seedLen outLen)).length ≤
      56 * linK * X ^ 6 := by
    calc _ ≤ (linK * X ^ 2) * (56 * X ^ 4) := Nat.mul_le_mul hl hf
      _ = 56 * linK * X ^ 6 := by ring
  unfold inlFactor initFactorP initFactor
  have ho : (prgParams secBits' seedLen outLen).outLen = outLen := rfl
  rw [ho]
  have e3 : 10 * (56 * linK * X ^ 6) = 560 * linK * X ^ 6 := by ring
  have hlin : 10 * linDescFactor ((handlerKit secBits secBits' seedLen outLen).H b) *
      SigabaNeo.fixFactor (Cipher.paramsWord (params secBits seedLen outLen)).length ≤
      560 * linK * X ^ 6 := by
    rw [Nat.mul_assoc]; omega
  have hrest : (handlerKit secBits secBits' seedLen outLen).q₀ +
      (handlerKit secBits secBits' seedLen outLen).q₁ * 1 + 2 * outLen + 4 * 1 + 17 +
      4 * stBound (prgParams secBits' seedLen outLen) + 21 ≤ (338 * (restA + 120) + 124) * X ^ 2 := by
    have : outLen ≤ X := by omega
    have : stBound (prgParams secBits' seedLen outLen) ≤ 8 * X := by omega
    have e : (338 * (restA + 120) + 124) * X ^ 2 = 338 * (restA + 120) * X ^ 2 + 124 * X ^ 2 := by
      ring
    have : 124 * X ≤ 124 * X ^ 2 := Nat.mul_le_mul_left _ hX2
    omega
  have : (338 * (restA + 120) + 124) * X ^ 2 ≤ (338 * (restA + 120) + 124) * X ^ 6 :=
    Nat.mul_le_mul_left _ h26
  have e4 : inlK * X ^ 6 = 560 * linK * X ^ 6 + (338 * (restA + 120) + 124) * X ^ 6 := by
    unfold inlK; ring
  omega

theorem redFactor_arith (D F S I X : ℕ) (hX : 1 ≤ X) (hSX : S ≤ 8 * X) (hi : F ≤ I * X ^ 6) :
    498960 * D * F + 11 * F + 36 + (10 + 700 + 36 * (2 + 2 * S)) ≤ redKf D I * X ^ 6 := by
  have h16 : X ≤ X ^ 6 := by
    calc X = X ^ 1 := (pow_one X).symm
      _ ≤ X ^ 6 := Nat.pow_le_pow_right hX (by norm_num)
  have a1 : 498960 * D * F ≤ 498960 * D * (I * X ^ 6) := Nat.mul_le_mul_left _ hi
  have e : redKf D I * X ^ 6 = 498960 * D * (I * X ^ 6) + 11 * (I * X ^ 6) + 1400 * X ^ 6 := by
    unfold redKf; ring
  rw [e]
  have : 1400 * X ≤ 1400 * X ^ 6 := Nat.mul_le_mul_left _ h16
  omega

/-- **The uniform bound on the reduction factor**: for all parameters and both bits,
`redFactor (handlerKit λ λ' ℓ L) postKit b ≤ redK · (λ + λ' + ℓ + L + 1)^6`. -/
theorem redFactor_handlerKit_le (b : Bool) :
    redFactor (handlerKit secBits secBits' seedLen outLen) postKit b ≤
      redK * (secBits + secBits' + seedLen + outLen + 1) ^ redD := by
  have hi := inlFactor_le secBits secBits' seedLen outLen b
  have hS := stBound_eq secBits' seedLen outLen
  unfold redFactor
  have hD : postKit.D = postDescLen := rfl
  have hc0 : postKit.c₀ = 700 := rfl
  have hc1 : postKit.c₁ = 36 := rfl
  rw [hD, hc0, hc1, redK_eq, show redD = 6 from rfl]
  exact redFactor_arith _ _ _ _ _ (by omega) (by omega) hi

end Foundations.StreamCipher.Uniform
