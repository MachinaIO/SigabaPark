import Definitions.Def_Foundations_CramerShoup_Kit
import Definitions.Def_Foundations_CRHF
import Definitions.Def_Foundations_AE
import Definitions.Def_Foundations_Impl_CarterWegmanPoly

/-!
# The Cramer–Shoup scheme `E_CS`: CCA security from DDH without random oracles (laws and games)

Boneh–Shoup (v0.6), Section 12.5 (p. 484–493). The scheme `E_CS` (Section 12.5.3, p. 488–489) over
a cyclic group `G = ⟨g⟩` of prime order `q`, a symmetric cipher `E_s = (E_s, D_s)` over `(K, M, C)`,
a hash function `H : G² → K` (a KDF) and a hash function `H' : G² → Z_q`:

  `G() := α ←R Z_q, u ← g^α; σ, τ ←R Z_q, h ← g^σ u^τ;`
  `       σ₁, τ₁, σ₂, τ₂ ←R Z_q, h₁ ← g^{σ₁} u^{τ₁}, h₂ ← g^{σ₂} u^{τ₂};`
  `       pk ← (u, h, h₁, h₂), sk ← (σ, τ, σ₁, τ₁, σ₂, τ₂)`,
  `E(pk, m) := β ←R Z_q, v ← g^β, w ← u^β, ρ ← H'(v, w), z ← h^β, z' ← (h₁ h₂^ρ)^β,`
  `            k ← H(v, z), c ←R E_s(k, m); output (v, w, z', c)`,
  `D(sk, (v, w, z', c)) := ρ ← H'(v, w); if v^{σ₁+ρσ₂} w^{τ₁+ρτ₂} = z'`
  `            then z ← v^σ w^τ, k ← H(v, z), m ← D_s(k, c) else m ← reject; output m`.

Theorem 12.9 (p. 489): if DDH holds in `G`, `E_s` is 1CCA secure, `H` is a secure KDF and `H'` is
collision resistant, then `E_CS` is (1)CCA secure, with
`1CCAadv*[A, E_CS] ≤ DDHadv + KDFadv + CRadv + (Q_d + 1)/q + 1CCAadv*[B_s, E_s]` (12.20).

This file fixes the scheme's **laws** (`Laws`) over the order-`q` subgroup of `Z_p^*`
(`DLog.ZpParams`), generic over a **target collision resistant** keyed hash `H'`
(`Foundations.TCRHash`, `Def_Foundations_CRHF`; see the modelling choices), a KDF
(`Foundations.KDF`) and a cipher with a reject output (`Foundations.OneCCACipher`,
`Def_Foundations_AE`), and the **games** of the proof of Theorem 12.9 (Fig. 12.3, Games 0–7), as laws
over the adversary's output. The hops are proved in `Def_Foundations_CramerShoup_Hops` and assembled
in `Def_Foundations_CramerShoup_Bound`.

## Spaces and encodings

* `G` is the set of encodings `P.elt a`, `a < q` (`InG`); `dlogOf v` is the exponent of `v ∈ G`.
* `H'` has keys `s ∈ {0,1}^{ℓ_H}` (part of the public key), messages `encodeTuple [v, w]` and digests
  of `t` bits; `ρ = val(H'(s, (v, w))) mod q` (`rhoOf`, `digestVal` reads the digest as a number,
  least significant bit first). With `2^t ≤ q` distinct digests give distinct `ρ`.
* `H : G × G → {0,1}^ℓ` is a KDF with `kdfParams P λ_K ℓ` (`X = Y = G`).
* `E_s` has keys `{0,1}^ℓ`, the message space of the scheme, and decryption with an explicit
  `reject` (`AE.sig`). A symmetric ciphertext longer than `ctLen` is rejected (the ciphertext space
  `C` is the words of at most `ctLen` bits; a clocked decryption machine reads bounded inputs).
* `pk = encodeTuple [s, u, h, h₁, h₂]`, ciphertexts `encodeTuple [v, w, z', c]`. The answer of `D`
  is `true :: m` or `[false]` (`reject`), `PKE.encResult`; `symDec` shows `D_s`'s output that way
  (`AE.decAnswerIn`).

## The laws (`Laws C impl D st`)

`G` outputs `(pkWord α R, st α R)` for `α ← D` and the rest `R = (s, σ, τ, σ₁, τ₁, σ₂, τ₂)` of the
key from `restLaw C D` (`s` uniform, the exponents from `D`); `E(pk, m)` is `β ← D`,
`csEnc α R β m`; `D(st α R, ĉ) = csDec α R ĉ` for **every** word `ĉ` (CCA decrypts arbitrary
queries). `D` is the implementation's exponent sampler (e.g. `NumberKit.expSampler q t`, at most
`c₀ = 1 + q/2^t` times uniform, as in `Def_Foundations_Impl_ElGamal`).

## The games (fixed challenge bit `b`)

All games run `A : Machine 2` against `hybO`: the challenge prefix `(v, w, z')` and key `k` are
fixed at initialization (Fig. 12.3); the encryption channel answers the first well-formed query
`(m₀, m₁)` with `(v, w, z', E_s(k, m_b))` (later queries: the empty word); the decryption channel
answers a query that is not the challenge: with `D_s(k, c)` if its prefix is `(v, w, z')`, and with
the rule `dq` otherwise. The state is the list of answered challenges and a flag, raised by
non-prefix queries satisfying `bad` (the flag is invisible to `A`; it measures the events `Z₄`,
`Z₅` of the book). `game C b A Dα Dβ Γ D kz dq bad` draws `α ← Dα`, `β ← Dβ`, `γ ← Γ α β`,
`R ← restLaw C D`, `k ← kz R β γ`, with `v = g^β`, `w = g^γ`,
`z' = v^{σ₁+ρσ₂} w^{τ₁+ρτ₂}` (computed with the secret key, Game 1):

| book | `Γ` | `kz` | `dq` |
| --- | --- | --- | --- |
| Game 1 | `γ = αβ` | `H(v, v^σ w^τ)` (`kReal`) | `D(sk, ·)` (`dqReal`) |
| Game 2 | `γ ←R Z_q` | `kReal` | `dqReal` |
| Game 3 | `γ ←R Z_q \ {αβ}` (`uniformNe`) | `kReal` | `dqReal` |
| Game 4 | as Game 3 | `kReal` | reject collisions (`dqColl`) |
| Game 5 | as Game 3 | `kReal` | reject collisions and `(v̂, ŵ) ∉ L_u` (`dqL`) |
| Game 6 | as Game 3 | `H(v, g^δ)`, `δ ←R Z_q` (`kHid`) | `dqL` |
| Game 7 | as Game 3 | `k ←R {0,1}^ℓ` (`kIdl`) | `dqL` |

## Modelling choices

* **TCR instead of CR for `H'`.** The book assumes `H'` collision resistant. We use a keyed `H'`
  whose key `s ←R {0,1}^{ℓ_H}` is part of the public key and assume target collision resistance
  (Attack Game 8.5), a weaker assumption (as in Cramer and Shoup's original scheme): in Game 4 the
  colliding pair is `(v, w)` against a query, and `(v, w)` is drawn before the public key, so the
  reduction commits to it before it learns `s`.
* The exponents of the scheme come from the sampler `D`; the hybrid analysis switches `α, β, γ`
  between `D` and the uniform law with explicit statistical steps; the key exponents
  `σ, τ, σ₁, τ₁, σ₂, τ₂` stay with `D` in all games, and the two information-theoretic steps
  (`RejectBound`, `HideClose` in `Def_Foundations_CramerShoup_Bound`) carry the factor of `D`.
* Group membership of `v, w` is checked by `D` (Remark 12.3); the membership of `z'` follows from
  the comparison.
-/

namespace Foundations

open SigabaNeo Cslib DLog NumberKit
open scoped ENNReal

namespace CramerShoup

/-- The components of `E_CS`: the group, the scheme's parameters, the keyed hash `H'`, the KDF
`H`, the symmetric cipher and the bound `ctLen` on symmetric ciphertexts. -/
structure Comp where
  /-- The group `⟨g⟩ ⊆ Z_p^*` of prime order `q`. -/
  P : ZpParams
  /-- The parameters of the public-key scheme. -/
  p : PKE.Params
  /-- The parameters of the keyed hash `H'`. -/
  pH : TCRHash.Params
  /-- The implementation of `H'`. -/
  hH : Impl TCRHash.sig
  /-- The parameters of the KDF `H`. -/
  pK : KDF.Params
  /-- The implementation of `H`. -/
  h : Impl KDF.sig
  /-- The parameters of the cipher `E_s`. -/
  pC : Cipher.Params
  /-- The implementation of `E_s` (with a reject output). -/
  e : Impl AE.sig
  /-- Symmetric ciphertexts have at most `ctLen` bits. -/
  ctLen : ℕ

/-- The rest of the key pair after `α`: the key `s` of `H'` and the exponents
`σ, τ, σ₁, τ₁, σ₂, τ₂`. -/
structure Rest where
  /-- The key of `H'`. -/
  s : List Bool
  /-- `σ`. -/
  σ : ℕ
  /-- `τ`. -/
  τ : ℕ
  /-- `σ₁`. -/
  σ₁ : ℕ
  /-- `τ₁`. -/
  τ₁ : ℕ
  /-- `σ₂`. -/
  σ₂ : ℕ
  /-- `τ₂`. -/
  τ₂ : ℕ

variable (C : Comp)

/-- The law of the rest of the key: `s ←R {0,1}^{ℓ_H}` and the six exponents from `D`. -/
noncomputable def restLaw (D : PMF ℕ) : PMF Rest :=
  (uniformWord C.pH.keyLen).bind fun s => D.bind fun σ => D.bind fun τ => D.bind fun σ₁ =>
    D.bind fun τ₁ => D.bind fun σ₂ => D.bind fun τ₂ => PMF.pure ⟨s, σ, τ, σ₁, τ₁, σ₂, τ₂⟩

/-- `v ∈ G`: `v` is the encoding of some `g^a`, `a < q`. -/
def InG (v : List Bool) : Prop := ∃ a, a < C.P.q ∧ C.P.elt a = v

open Classical in
/-- The exponent of `v ∈ G` (the least `a < q` with `g^a = v`; `0` outside `G`). -/
noncomputable def dlogOf (v : List Bool) : ℕ :=
  if h : ∃ a, a < C.P.q ∧ C.P.elt a = v then Nat.find h else 0

/-- A digest read as a number, least significant bit first. -/
def digestVal : List Bool → ℕ
  | [] => 0
  | b :: d => (if b then 1 else 0) + 2 * digestVal d

/-- `H'(s, x)` is a point mass (`H'` is deterministic). -/
theorem tcrHash_pure (s x : List Bool) : ∃ y, TCRHash.hash C.pH C.hH s x = PMF.pure y := by
  obtain ⟨y, hy⟩ := CarterWegmanPoly.run_pure (C.hH.machine TCRHash.Alg.hash)
    (C.hH.deterministic TCRHash.Alg.hash rfl) (encodeTuple (TCRHash.paramsWord C.pH :: [s, x]))
  refine ⟨(decodeTuple (TCRHash.sig TCRHash.Alg.hash).outputs.length y).getD 0 [], ?_⟩
  unfold TCRHash.hash out1 Impl.run
  rw [hy]
  simp

/-- `H(x, y)` is a point mass (the KDF is deterministic). -/
theorem kdf_pure (x y : List Bool) : ∃ z, KDF.eval C.pK C.h x y = PMF.pure z := by
  obtain ⟨z, hz⟩ := CarterWegmanPoly.run_pure (C.h.machine KDF.Alg.eval)
    (C.h.deterministic KDF.Alg.eval rfl) (encodeTuple (KDF.paramsWord C.pK :: [x, y]))
  refine ⟨(decodeTuple (KDF.sig KDF.Alg.eval).outputs.length z).getD 0 [], ?_⟩
  unfold KDF.eval out1 Impl.run
  rw [hz]
  simp

/-- The digest `H'(s, x)`. -/
noncomputable def dig (s x : List Bool) : List Bool := Classical.choose (tcrHash_pure C s x)

theorem hash_eq_dig (s x : List Bool) : TCRHash.hash C.pH C.hH s x = PMF.pure (dig C s x) :=
  Classical.choose_spec (tcrHash_pure C s x)

/-- `ρ = H'(s, (v, w))` as an element of `Z_q`. -/
noncomputable def rhoOf (s v w : List Bool) : ℕ := digestVal (dig C s (encodeTuple [v, w])) % C.P.q

/-! ### Exponents -/

/-- The exponent of `h = g^σ u^τ`. -/
def hE (α : ℕ) (R : Rest) : ℕ := (R.σ + α * R.τ) % C.P.q

/-- The exponent of `h₁ = g^{σ₁} u^{τ₁}`. -/
def h1E (α : ℕ) (R : Rest) : ℕ := (R.σ₁ + α * R.τ₁) % C.P.q

/-- The exponent of `h₂ = g^{σ₂} u^{τ₂}`. -/
def h2E (α : ℕ) (R : Rest) : ℕ := (R.σ₂ + α * R.τ₂) % C.P.q

/-- `f(v, w) = v^σ w^τ` for `v = g^a`, `w = g^b`, as an exponent (12.13). -/
def fE (R : Rest) (a b : ℕ) : ℕ := (a * R.σ + b * R.τ) % C.P.q

/-- `f'(v, w, ρ) = v^{σ₁+ρσ₂} w^{τ₁+ρτ₂}` for `v = g^a`, `w = g^b`, as an exponent (12.16). -/
def fpE (R : Rest) (a b ρ : ℕ) : ℕ := (a * (R.σ₁ + ρ * R.σ₂) + b * (R.τ₁ + ρ * R.τ₂)) % C.P.q

/-- The public key `(s, u, h, h₁, h₂)`. -/
def pkWord (α : ℕ) (R : Rest) : List Bool :=
  encodeTuple [R.s, C.P.elt α, C.P.elt (hE C α R), C.P.elt (h1E C α R), C.P.elt (h2E C α R)]

/-! ### Encryption and decryption -/

/-- `E(pk, m)` with the randomness `β`: `v = g^β`, `w = u^β`, `ρ = H'(v, w)`, `z = h^β`,
`z' = (h₁ h₂^ρ)^β`, `k ← H(v, z)`, `c ← E_s(k, m)`; output `(v, w, z', c)`. -/
noncomputable def csEnc (α : ℕ) (R : Rest) (β : ℕ) (m : List Bool) : PMF (List Bool) :=
  (KDF.eval C.pK C.h (C.P.elt β) (C.P.elt (hE C α R * β % C.P.q))).bind fun k =>
    (AE.enc C.pC C.e k m).map fun c =>
      encodeTuple [C.P.elt β, C.P.elt (α * β % C.P.q),
        C.P.elt ((h1E C α R + rhoOf C R.s (C.P.elt β) (C.P.elt (α * β % C.P.q)) * h2E C α R) * β
          % C.P.q), c]

/-- `D_s(k, c)` shown as `true :: m` or `[false]`; ciphertexts longer than `ctLen` are rejected. -/
noncomputable def symDec (k c : List Bool) : PMF (List Bool) :=
  if c.length ≤ C.ctLen then (AE.dec C.pC C.e k c).map (AE.decAnswerIn C.pC) else PMF.pure [false]

/-- The decryption of `(v, w, z', c)` with `v = g^a`, `w = g^b` in `G`: the check
`z' = f'(v, w, ρ)`, then `k ← H(v, f(v, w))` and `D_s(k, c)`. -/
noncomputable def decCore (R : Rest) (v w z' c : List Bool) : PMF (List Bool) :=
  if z' = C.P.elt (fpE C R (dlogOf C v) (dlogOf C w) (rhoOf C R.s v w)) then
    (KDF.eval C.pK C.h v (C.P.elt (fE C R (dlogOf C v) (dlogOf C w)))).bind fun k => symDec C k c
  else PMF.pure [false]

open Classical in
/-- **`D(sk, ĉ)`**: parse `ĉ = (v, w, z', c)`, check `v, w ∈ G` (Remark 12.3), then `decCore`;
everything else is `reject`. -/
noncomputable def csDec (R : Rest) (ĉ : List Bool) : PMF (List Bool) :=
  match decodeArgs 4 ĉ with
  | some [v, w, z', c] => if InG C v ∧ InG C w then decCore C R v w z' c else PMF.pure [false]
  | _ => PMF.pure [false]

/-- **The output laws of an implementation of `E_CS`** with the exponent sampler `D` and the
secret-key encoding `st`. -/
structure Laws (impl : Impl PKE.sig) (D : PMF ℕ) (st : ℕ → Rest → List Bool) : Prop where
  keyGen : PKE.keyGen C.p impl =
    D.bind fun α => (restLaw C D).map fun R => (pkWord C α R, st α R)
  enc : ∀ α ∈ D.support, ∀ R ∈ (restLaw C D).support, ∀ m, PKE.IsMsg C.p m →
    PKE.enc C.p impl (pkWord C α R) m = D.bind fun β => csEnc C α R β m
  dec : ∀ α ∈ D.support, ∀ R ∈ (restLaw C D).support, ∀ ĉ,
    PKE.dec C.p impl (st α R) ĉ = csDec C R ĉ

/-! ### The games -/

/-- `ĉ` has the challenge prefix: `ĉ = (v, w, z', c)` for some `c`. -/
def HasPre (v w z' ĉ : List Bool) : Prop := ∃ c, decodeArgs 4 ĉ = some [v, w, z', c]

open Classical in
/-- The answer to a decryption query `ĉ` in the games, with the challenge prefix `(v, w, z')` and
key `k`: `D_s(k, c)` when `ĉ = (v, w, z', c)`, the rule `dq` otherwise. -/
noncomputable def decAns (v w z' k : List Bool) (dq : List Bool → PMF (List Bool))
    (ĉ : List Bool) : PMF (List Bool) :=
  if h : HasPre v w z' ĉ then symDec C k (Classical.choose h) else dq ĉ

open Classical in
/-- Whether a query raises the flag: it does not have the challenge prefix and satisfies `bad`. -/
noncomputable def raises (v w z' : List Bool) (bad : List Bool → Prop) (ĉ : List Bool) : Bool :=
  decide (¬ HasPre v w z' ĉ ∧ bad ĉ)

/-- The answer to an encryption query `q` with the bit `b`, the prefix `(v, w, z')` and key `k`: if
`q` encodes `(m₀, m₁)`, messages of the same length, the law of `(v, w, z', E_s(k, m_b))`. -/
noncomputable def encAns (b : Bool) (v w z' k q : List Bool) : Option (PMF (List Bool)) :=
  match decodeArgs 2 q with
  | some [m₀, m₁] =>
    if PKE.IsMsg C.p m₀ ∧ PKE.IsMsg C.p m₁ ∧ m₀.length = m₁.length then
      some ((AE.enc C.pC C.e k (if b then m₁ else m₀)).map fun c => encodeTuple [v, w, z', c])
    else none
  | _ => none

/-- **The challenger of the games** (Fig. 12.3 with the line-(5) rule `dq`), on states
`(answered challenges, flag)`. -/
noncomputable def hybO (b : Bool) (v w z' k : List Bool) (dq : List Bool → PMF (List Bool))
    (bad : List Bool → Prop) :
    Fin 2 × List Bool → StateT (List (List Bool) × Bool) PMF (List Bool) := fun q st =>
  if q.1 = PKE.encOp then
    if st.1 ≠ [] then PMF.pure ([], st) else
      match encAns C b v w z' k q.2 with
      | some μ => μ.map fun c => (c, (st.1 ++ [c], st.2))
      | none => PMF.pure ([], st)
  else
    if q.2 ∈ st.1 then PMF.pure ([], st) else
      (decAns C v w z' k dq q.2).map fun x =>
        (PKE.encResult (PKE.decodeResult C.p x), (st.1, st.2 || raises v w z' bad q.2))

/-- The challenge prefix `(g^β, g^γ, f'(g^β, g^γ, ρ))`, computed with the secret key. -/
noncomputable def zpOf (R : Rest) (β γ : ℕ) : List Bool :=
  C.P.elt (fpE C R β γ (rhoOf C R.s (C.P.elt β) (C.P.elt γ)))

/-- One run of the adversary in the games. -/
noncomputable def run (b : Bool) (A : Machine 2) (α : ℕ) (R : Rest) (β γ : ℕ) (k : List Bool)
    (dq : List Bool → PMF (List Bool)) (bad : List Bool → Prop) :
    PMF (List Bool × (List (List Bool) × Bool)) :=
  A.runWith (hybO C b (C.P.elt β) (C.P.elt γ) (zpOf C R β γ) k dq bad)
    (PKE.view C.p (pkWord C α R)) ([], false)

/-- A game: `α ← Dα`, `β ← Dβ`, `γ ← Γ α β`, `R ← restLaw C D`, `k ← kz R β γ`, then `run` with
the rules `dq α R β γ` and `bad α R β γ`. -/
noncomputable def game (b : Bool) (A : Machine 2) (Dα Dβ : PMF ℕ) (Γ : ℕ → ℕ → PMF ℕ) (D : PMF ℕ)
    (kz : Rest → ℕ → ℕ → PMF (List Bool))
    (dq : ℕ → Rest → ℕ → ℕ → List Bool → PMF (List Bool))
    (bad : ℕ → Rest → ℕ → ℕ → List Bool → Prop) :
    PMF (List Bool × (List (List Bool) × Bool)) :=
  Dα.bind fun α => Dβ.bind fun β => (Γ α β).bind fun γ => (restLaw C D).bind fun R =>
    (kz R β γ).bind fun k => run C b A α R β γ k (dq α R β γ) (bad α R β γ)

/-- The event "the adversary outputs `1`". -/
def win {σ : Type} : Set (List Bool × σ) := {x | x.1 = [true]}

/-- The event "the flag was raised". -/
def flag : Set (List Bool × (List (List Bool) × Bool)) := {x | x.2.2 = true}

/-- `Pr[E]` as a real number. -/
noncomputable def pr {β : Type} (μ : PMF β) (E : Set β) : ℝ := (μ.toOuterMeasure E).toReal

/-! #### The choices of `γ`, of `k` and of the rules -/

/-- Game 1: `γ = αβ`. -/
noncomputable def gDH : ℕ → ℕ → PMF ℕ := fun α β => PMF.pure (α * β % C.P.q)

/-- Game 2: `γ ←R Z_q`. -/
noncomputable def gU : ℕ → ℕ → PMF ℕ := fun _ _ => uniformZ C.P.q

/-- The uniform law on `Z_q \ {x}` (for `q ≥ 2`; the point `0` otherwise). -/
noncomputable def uniformNe (q x : ℕ) : PMF ℕ :=
  if h : ((Finset.range q).erase x).Nonempty then
    Cslib.Probability.PMF.uniformOfFinset ((Finset.range q).erase x) h
  else PMF.pure 0

/-- Game 3: `γ ←R Z_q \ {αβ}`. -/
noncomputable def gNe : ℕ → ℕ → PMF ℕ := fun α β => uniformNe C.P.q (α * β % C.P.q)

/-- Games 1–5: `k ← H(v, f(v, w))`. -/
noncomputable def kReal : Rest → ℕ → ℕ → PMF (List Bool) := fun R β γ =>
  KDF.eval C.pK C.h (C.P.elt β) (C.P.elt (fE C R β γ))

/-- Game 6: `k ← H(v, g^δ)`, `δ ←R Z_q`. -/
noncomputable def kHid : Rest → ℕ → ℕ → PMF (List Bool) := fun _ β _ =>
  (uniformZ C.P.q).bind fun δ => KDF.eval C.pK C.h (C.P.elt β) (C.P.elt δ)

/-- Game 7: `k ←R {0,1}^ℓ`. -/
noncomputable def kIdl : Rest → ℕ → ℕ → PMF (List Bool) := fun _ _ _ => uniformWord C.pC.keyLen

/-- The non-prefix query `ĉ = (v̂, ŵ, ẑ', ĉ_s)` has `v̂, ŵ ∈ G`, `(v̂, ŵ) ≠ (g^β, g^γ)` and
`H'(s, (v̂, ŵ)) = H'(s, (g^β, g^γ))`: `Coll` of Game 4. -/
def Coll (R : Rest) (β γ : ℕ) (ĉ : List Bool) : Prop :=
  ∃ v₁ w₁ z₁ c, decodeArgs 4 ĉ = some [v₁, w₁, z₁, c] ∧ InG C v₁ ∧ InG C w₁ ∧
    (v₁, w₁) ≠ (C.P.elt β, C.P.elt γ) ∧
    dig C R.s (encodeTuple [v₁, w₁]) = dig C R.s (encodeTuple [C.P.elt β, C.P.elt γ])

/-- The query `ĉ = (v̂, ŵ, ẑ', ĉ_s)` has `v̂, ŵ ∈ G` and `(v̂, ŵ) ∉ L_u`: `ŵ ≠ v̂^α`. -/
def OffL (α : ℕ) (ĉ : List Bool) : Prop :=
  ∃ v₁ w₁ z₁ c, decodeArgs 4 ĉ = some [v₁, w₁, z₁, c] ∧ InG C v₁ ∧ InG C w₁ ∧
    dlogOf C w₁ ≠ α * dlogOf C v₁ % C.P.q

/-- The query passes the check `ẑ' = f'(v̂, ŵ, ρ̂)` of `D`. -/
def Passes (R : Rest) (ĉ : List Bool) : Prop :=
  ∃ v₁ w₁ z₁ c, decodeArgs 4 ĉ = some [v₁, w₁, z₁, c] ∧ InG C v₁ ∧ InG C w₁ ∧
    z₁ = C.P.elt (fpE C R (dlogOf C v₁) (dlogOf C w₁) (rhoOf C R.s v₁ w₁))

/-- Games 1–3: the real decryption. -/
noncomputable def dqReal : ℕ → Rest → ℕ → ℕ → List Bool → PMF (List Bool) := fun _ R _ _ =>
  csDec C R

open Classical in
/-- Game 4: reject `Coll` queries. -/
noncomputable def dqColl : ℕ → Rest → ℕ → ℕ → List Bool → PMF (List Bool) := fun _ R β γ ĉ =>
  if Coll C R β γ ĉ then PMF.pure [false] else csDec C R ĉ

open Classical in
/-- Games 5–7: reject `Coll` queries and queries off `L_u`. -/
noncomputable def dqL : ℕ → Rest → ℕ → ℕ → List Bool → PMF (List Bool) := fun α R β γ ĉ =>
  if OffL C α ĉ ∨ Coll C R β γ ĉ then PMF.pure [false] else csDec C R ĉ

/-- No flag. -/
def badNone : ℕ → Rest → ℕ → ℕ → List Bool → Prop := fun _ _ _ _ _ => False

/-- The flag of the hop from Game 3 to Game 4: a `Coll` query. -/
def badColl : ℕ → Rest → ℕ → ℕ → List Bool → Prop := fun _ R β γ ĉ => Coll C R β γ ĉ

/-- The flag of the hop from Game 4 to Game 5 (the event `Z₅`): a query off `L_u`, without
collision, that passes the check. -/
def badL : ℕ → Rest → ℕ → ℕ → List Bool → Prop := fun α R β γ ĉ =>
  OffL C α ĉ ∧ ¬ Coll C R β γ ĉ ∧ Passes C R ĉ

end CramerShoup

end Foundations
