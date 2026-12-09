import Definitions.Def_Foundations_PRF

/-!
# The cascade, NMAC, and secure PRFs on variable-length inputs

Boneh–Shoup, *A Graduate Course in Applied Cryptography* (v0.6):

* Section 6.4.2 (p. 229): the **cascade** `F*` of a PRF `F` defined over `(K, X, K)`, a PRF over
  `(K, X^{≤ℓ}, K)`:

    `F*(k, (a₁, …, a_v)) := t ← k; for i ← 1 to v do t ← F(t, aᵢ); output t`.

  Theorem 6.4: if `F` is a secure PRF, `F*` is a prefix-free secure PRF, with
  `PRFpfadv[A, F*] ≤ Q ℓ · PRFadv[B, F]`.
* Definition 6.4 (p. 232): an **extendable** PRF over `(K, X^{≤ℓ}, Y)`: `PF(k, x) = PF(k, y)`
  implies `PF(k, x ‖ a) = PF(k, y ‖ a)`. The cascade is extendable (`cascade_extendable`).
* Section 6.5.1.2 (p. 233–234): **NMAC**, the encrypted cascade
  `NMAC((k₁, k₂), m) := F(k₂, F*(k₁, m) ‖ fpad)`, where `t ↦ t ‖ fpad` embeds `K = {0,1}^κ` into
  `X = {0,1}^n` (`κ ≤ n`, `fpad` a fixed pad of `n − κ` bits). Theorem 6.7: NMAC is a secure PRF
  over `(K², X^{≤ℓ}, K)`, with
  `PRFadv[A, NMAC] ≤ Q(ℓ + 1) · PRFadv[B₁, F] + PRFadv[B₂, F] + Q²/(2|K|)`.

## Secure PRFs on `X^{≤ℓ}` (`VarPRF`)

`Foundations.PRF.Secure` is Attack Game 4.2 for a PRF on a fixed input space `{0,1}^n`. NMAC (and
the HMAC constructions of Section 8.7) are secure PRFs on the **variable-length** space `X^{≤ℓ}`
(Theorem 6.7 says "secure PRF defined over `(K², X^{≤ℓ}, K)`"), so this file states Attack Game 4.2
for a PRF over `(K, X^{≤ℓ}, Y)`, with the spaces and the encoding of `PrefixFreePRF`
(`Def_Foundations_PRF`): an input `(a₁, …, a_j)` with `j ≤ ℓ` blocks `aᵢ ∈ {0,1}^n` is given to `F`
as the word `encodeTuple [a₁, …, a_j]`, and `F` receives the parameters `(1^λ, 1^κ, 1^n, 1^m, 1^ℓ)`.

* `vlOracle p g`: the challenger. A query that encodes a sequence in `X^{≤ℓ}` (the empty sequence
  included, as in the book's `X^{≤ℓ}`) is answered with its recorded answer if it was asked
  before, and with a fresh `y ← g(xs)` (recorded) otherwise; other queries are answered with the
  empty word and change nothing. With `g = F(k, ·)` (`PrefixFreePRF.realFun`, a deterministic `F`)
  this is `f = F(k, ·)`; with fresh uniform answers (`PrefixFreePRF.idealFun`) it is a lazily
  sampled `f ←R Funs[X^{≤ℓ}, Y]` (the "faithful gnome" of Section 4.4.2), exactly as in the
  prefix-free game of `Def_Foundations_PRF`, but **without** the prefix-freeness restriction.
* `VarPRF.Secure p impl` with `λ` bits: `2^λ · PRFadv[A, F]² ≤ cost A` for every `A : Machine 1`.
  The experiments take the word the adversary runs on as an argument (`vlExp pw`), which the
  reductions of the HMAC proof use (`Def_Foundations_Impl_HMAC_Secure`).

## The constructions as laws

* `cascade F t xs`: `F*(t, xs)` for a function `F : K × X → K` given on words;
* `nmacFun F κ fpad k xs`: `F(k₂, F*(k₁, xs) ‖ fpad)` with `k₁ = k[0 .. κ)`, `k₂ = k[κ ..)` (the
  key `(k₁, k₂) ∈ K²` is the word `k₁ ‖ k₂` of `2κ` bits);
* `Computes pF f F`: the PRF machine `f` computes `F` on `K × X`;
* `IsCascade`, `IsNMAC`: the laws of a PRF machine on `X^{≤ℓ}` implementing `F*` and NMAC on keys
  of the right length and every input in `X^{≤ℓ}`.

The parameters: `cascadeParams pF ℓ λ' = (λ', κ, n, κ, ℓ)` and `nmacParams pF ℓ λ' =
(λ', 2κ, n, κ, ℓ)` for `pF = (λ, κ, n, m)` (with `m = κ`: `F` is over `(K, X, K)`).
-/

namespace Foundations

open SigabaNeo

/-! ### Secure PRFs on variable-length inputs -/

namespace VarPRF

open Classical in
/-- **The challenger of Attack Game 4.2 on `X^{≤ℓ}`**, with fresh answers drawn from `g`. The
state is the table of the answered inputs with their answers. -/
noncomputable def vlOracle (p : PrefixFreePRF.Params) (g : List (List Bool) → PMF (List Bool)) :
    Fin 1 × List Bool → StateT (List (List (List Bool) × List Bool)) PMF (List Bool) :=
  fun q st =>
    match decodeBy PrefixFreePRF.tupleEmb q.2 with
    | some xs =>
      if PrefixFreePRF.IsInput p xs then
        match st.find? (fun e => decide (e.1 = xs)) with
        | some e => PMF.pure (e.2, st)
        | none => (g xs).map fun y => (y, st ++ [(xs, y)])
      else PMF.pure ([], st)
    | none => PMF.pure ([], st)

/-- The experiment with fresh answers `g ← gLaw`, the adversary running on the word `pw`. -/
noncomputable def vlExp (pw : List Bool) (p : PrefixFreePRF.Params)
    (gLaw : PMF (List (List Bool) → PMF (List Bool))) (A : Machine 1) :
    PMF (List Bool × List (List (List Bool) × List Bool)) :=
  gLaw.bind fun g => A.runWith (vlOracle p g) pw []

/-- **Security on `X^{≤ℓ}` with `λ` bits** (Attack Game 4.2 and Definition 4.2 for a PRF over
`(K, X^{≤ℓ}, Y)`): every adversary has `cost / PRFadv² ≥ 2^λ`. -/
def Secure (p : PrefixFreePRF.Params) (impl : Impl PRF.sig) : Prop :=
  ∀ A : Machine 1,
    IndistBits p.secBits A.cost
      (outputsOne (vlExp (PrefixFreePRF.paramsWord p) p (PrefixFreePRF.realFun p impl) A))
      (outputsOne (vlExp (PrefixFreePRF.paramsWord p) p (PrefixFreePRF.idealFun p) A))

/-- The challenger reads the fresh-answer function only on inputs in `X^{≤ℓ}`. -/
theorem vlOracle_congr (p : PrefixFreePRF.Params) {g g' : List (List Bool) → PMF (List Bool)}
    (h : ∀ xs, PrefixFreePRF.IsInput p xs → g xs = g' xs) : vlOracle p g = vlOracle p g' := by
  funext q st
  unfold vlOracle
  split
  · rename_i xs _
    split_ifs with hx
    · rw [h xs hx]
    · rfl
  · rfl

end VarPRF

/-- A secure PRF over `(K, X^{≤ℓ}, Y)` at the parameters `p`: well-formedness (`0`) and security
on `X^{≤ℓ}` (`1`). -/
def VarPRF (p : PrefixFreePRF.Params) : Primitive where
  Params := PrefixFreePRF.Params
  params := p
  encodeParams := PrefixFreePRF.paramsWord
  Alg := PRF.Alg
  sig := PRF.sig
  PropIndex := Fin 2
  prop i p impl := if i = 0 then PrefixFreePRF.WellFormed p impl else VarPRF.Secure p impl
  cost _ impl := PRF.cost impl

namespace NMAC

/-! ### The cascade and NMAC -/

/-- **The cascade** `F*(t, (a₁, …, a_v))`: `t ← F(t, aᵢ)` for `i = 1, …, v`. -/
def cascade (F : List Bool → List Bool → List Bool) (t : List Bool) (xs : List (List Bool)) :
    List Bool :=
  xs.foldl F t

/-- **NMAC** `F(k₂, F*(k₁, xs) ‖ fpad)`, with `k₁` the first `κ` bits of the key and `k₂` the
rest. -/
def nmacFun (F : List Bool → List Bool → List Bool) (kappa : ℕ) (fpad k : List Bool)
    (xs : List (List Bool)) : List Bool :=
  F (k.drop kappa) (cascade F (k.take kappa) xs ++ fpad)

@[simp] theorem cascade_nil (F : List Bool → List Bool → List Bool) (t : List Bool) :
    cascade F t [] = t := rfl

@[simp] theorem cascade_cons (F : List Bool → List Bool → List Bool) (t a : List Bool)
    (xs : List (List Bool)) : cascade F t (a :: xs) = cascade F (F t a) xs := rfl

theorem cascade_append (F : List Bool → List Bool → List Bool) (t : List Bool)
    (xs ys : List (List Bool)) : cascade F t (xs ++ ys) = cascade F (cascade F t xs) ys := by
  unfold cascade
  rw [List.foldl_append]

/-- **The cascade is extendable** (Definition 6.4). -/
theorem cascade_extendable (F : List Bool → List Bool → List Bool) (k : List Bool)
    (xs ys : List (List Bool)) (a : List Bool) (h : cascade F k xs = cascade F k ys) :
    cascade F k (xs ++ [a]) = cascade F k (ys ++ [a]) := by
  rw [cascade_append, cascade_append, h]

/-- The cascade stays in `K = {0,1}^κ` when `F` does. -/
theorem length_cascade (F : List Bool → List Bool → List Bool) (kappa n : ℕ)
    (hF : ∀ t a, t.length = kappa → a.length = n → (F t a).length = kappa) :
    ∀ (xs : List (List Bool)) (t : List Bool), t.length = kappa → (∀ a ∈ xs, a.length = n) →
      (cascade F t xs).length = kappa
  | [], t, ht, _ => ht
  | a :: xs, t, ht, hxs => by
    rw [cascade_cons]
    exact length_cascade F kappa n hF xs _ (hF t a ht (hxs a (by simp)))
      fun b hb => hxs b (by simp [hb])

/-! ### Parameters and laws -/

/-- `F` computes the function `F'` on `K × X`. -/
def Computes (pF : PRF.Params) (f : Impl PRF.sig) (F : List Bool → List Bool → List Bool) : Prop :=
  ∀ k x : List Bool, k.length = pF.keyLen → x.length = pF.inLen → PRF.eval pF f k x = PMF.pure (F k x)

/-- The parameters `(λ, κ, n, κ)` of a PRF `F` over `(K, X, K)` with `K = {0,1}^κ`,
`X = {0,1}^n`. -/
def prfP (secBits kappa n : ℕ) : PRF.Params :=
  { secBits := secBits, keyLen := kappa, inLen := n, outLen := kappa }

/-- The parameters of the cascade `F*` over `(K, X^{≤ℓ}, K)` with `λ'` bits. -/
def cascadeParams (pF : PRF.Params) (ell secBits' : ℕ) : PrefixFreePRF.Params :=
  { secBits := secBits', keyLen := pF.keyLen, blockLen := pF.inLen, outLen := pF.keyLen,
    maxBlocks := ell }

/-- The parameters of NMAC over `(K², X^{≤ℓ}, K)` with `λ'` bits. -/
def nmacParams (pF : PRF.Params) (ell secBits' : ℕ) : PrefixFreePRF.Params :=
  { secBits := secBits', keyLen := pF.keyLen + pF.keyLen, blockLen := pF.inLen,
    outLen := pF.keyLen, maxBlocks := ell }

/-- **The laws of the cascade**: `F*(k, xs) = cascade F k xs` on keys of `κ` bits and inputs in
`X^{≤ℓ}`. -/
def IsCascade (pF : PRF.Params) (ell secBits' : ℕ) (F : List Bool → List Bool → List Bool)
    (impl : Impl PRF.sig) : Prop :=
  ∀ (k : List Bool) (xs : List (List Bool)), k.length = pF.keyLen →
    PrefixFreePRF.IsInput (cascadeParams pF ell secBits') xs →
    PrefixFreePRF.eval (cascadeParams pF ell secBits') impl k xs = PMF.pure (cascade F k xs)

/-- **The laws of NMAC** with the pad `fpad`: `NMAC(k, xs) = nmacFun F κ fpad k xs` on keys of
`2κ` bits and inputs in `X^{≤ℓ}`. -/
def IsNMAC (pF : PRF.Params) (ell secBits' : ℕ) (fpad : List Bool)
    (F : List Bool → List Bool → List Bool) (impl : Impl PRF.sig) : Prop :=
  ∀ (k : List Bool) (xs : List (List Bool)), k.length = pF.keyLen + pF.keyLen →
    PrefixFreePRF.IsInput (nmacParams pF ell secBits') xs →
    PrefixFreePRF.eval (nmacParams pF ell secBits') impl k xs =
      PMF.pure (nmacFun F pF.keyLen fpad k xs)

/-- The function of a well-formed PRF over `(K, X, K)` keeps `K`. -/
theorem length_of_computes (pF : PRF.Params) (f : Impl PRF.sig) (F : List Bool → List Bool → List Bool)
    (hc : Computes pF f F) (hw : PRF.WellFormed pF f) (hm : pF.outLen = pF.keyLen) :
    ∀ t a, t.length = pF.keyLen → a.length = pF.inLen → (F t a).length = pF.keyLen := by
  intro t a ht ha
  have := hw t a ht ha (F t a) (by rw [hc t a ht ha]; exact PMF.mem_support_pure_iff _ _ |>.mpr rfl)
  rw [this, hm]

/-- A machine with the laws of the cascade is well formed when `F` is. -/
theorem wellFormed_of_isCascade (pF : PRF.Params) (ell secBits' : ℕ) (f : Impl PRF.sig)
    (F : List Bool → List Bool → List Bool) (hc : Computes pF f F) (hw : PRF.WellFormed pF f)
    (hm : pF.outLen = pF.keyLen) (impl : Impl PRF.sig) (h : IsCascade pF ell secBits' F impl) :
    PrefixFreePRF.WellFormed (cascadeParams pF ell secBits') impl := by
  intro k xs hk hxs y hy
  rw [h k xs hk hxs, PMF.mem_support_pure_iff] at hy
  rw [hy]
  exact length_cascade F pF.keyLen pF.inLen (length_of_computes pF f F hc hw hm) xs k hk hxs.2

/-- A machine with the laws of NMAC is well formed when `F` is (and `|fpad| = n − κ`). -/
theorem wellFormed_of_isNMAC (pF : PRF.Params) (ell secBits' : ℕ) (fpad : List Bool)
    (hpad : pF.keyLen + fpad.length = pF.inLen) (f : Impl PRF.sig)
    (F : List Bool → List Bool → List Bool) (hc : Computes pF f F) (hw : PRF.WellFormed pF f)
    (hm : pF.outLen = pF.keyLen) (impl : Impl PRF.sig) (h : IsNMAC pF ell secBits' fpad F impl) :
    PrefixFreePRF.WellFormed (nmacParams pF ell secBits') impl := by
  intro k xs hk hxs y hy
  have hk' : k.length = pF.keyLen + pF.keyLen := hk
  rw [h k xs hk' hxs, PMF.mem_support_pure_iff] at hy
  rw [hy]
  have hF := length_of_computes pF f F hc hw hm
  have h1 : (k.take pF.keyLen).length = pF.keyLen := by simp [hk']
  have h2 : (k.drop pF.keyLen).length = pF.keyLen := by simp [hk']
  have h3 := length_cascade F pF.keyLen pF.inLen hF xs _ h1 hxs.2
  exact hF _ _ h2 (by rw [List.length_append, h3, hpad])

end NMAC

end Foundations
