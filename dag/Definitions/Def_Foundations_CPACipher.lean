import Definitions.Def_Foundations_Cipher

/-!
# Ciphers secure against chosen plaintext attack

Boneh–Shoup, *A Graduate Course in Applied Cryptography* (v0.6), Section 5.3: a cipher
`E = (E, D)` defined over `(K, M, C)` is **CPA secure** (Attack Game 5.2 and Definition 5.2,
pp. 181–182). The primitive `CPACipher p` has the syntax of `Foundations.Cipher` unchanged (same
parameters, same algorithms, same correctness, same cost); only its security proposition differs.

**Spaces.** As for `Foundations.Cipher`: keys uniform in `K = {0,1}^ℓ` (`keyLen`), messages the
words whose length lies in `msgLens`, ciphertexts the implementation's.

**Algorithms.** (as for `Foundations.Cipher`)

| Algorithm | Inputs | Outputs | Randomized |
| --- | --- | --- | --- |
| `E` | `k`, `m` | `c` | yes |
| `D` | `k`, `c` | `m` | no |

**Propositions.**

1. `Correct` (`Foundations.Cipher.Correct`): `Pr[D(k, E(k, m)) = m] = 1` for every key `k` and
   message `m`.
2. `CPASecure` with `λ` bits (Attack Game 5.2): the challenger draws `k ←R K`; the adversary
   `A : Machine 1` sends any number of adaptively chosen queries `(m_{i0}, m_{i1})` (a word
   `encodeTuple [m_{i0}, m_{i1}]`, both messages in `M` and of the same length) on its only
   channel, each answered with a fresh `c_i ←R E(k, m_{ib})` under the same key; malformed queries
   are answered with the empty word. For every adversary, `2^λ · CPAadv[A, E]² ≤ cost A`, where
   `CPAadv[A, E] = |Pr[W₀] − Pr[W₁]|` and `W_b` is the event that `A` outputs `1` in Experiment `b`.

The game is stated for an arbitrary encryption law `E(k, ·)` (`CPASecureFor`), so that ciphers with
another decryption syntax (authenticated encryption, `Foundations.AE`) reuse it verbatim.

**Cost.** As for `Foundations.Cipher`: the worst-case steps of one run each of `E` and `D`, plus the
description length of each machine.

**Parameter conditions.** With `msgLens = ∅` no query is well formed, the two experiments
coincide and every cipher is CPA secure; the instantiation must take `M ≠ ∅`.

**Modelling choices.** The challenger of Experiment `b` keeps no state (every well-formed query is
answered; the book places no bound on their number, the adversary's clock does). "Of the same
length" is checked literally (`m₀.length = m₁.length`).
-/

namespace Foundations

open SigabaNeo

namespace CPACipher

open Cipher

/-- The message `m_b` selected by a left-or-right query `q = (m₀, m₁)` of Experiment `b`, if `q`
is well formed: both are messages of the same length. -/
noncomputable def lorPair (p : Cipher.Params) (b : Bool) (q : List Bool) : Option (List Bool) :=
  match decodeArgs 2 q with
  | some [m₀, m₁] =>
    if IsMsg p m₀ ∧ IsMsg p m₁ ∧ m₀.length = m₁.length then some (if b then m₁ else m₀)
    else none
  | _ => none

/-- The challenger of Experiment `b` of Attack Game 5.2, for the encryption law `encK = E(k, ·)`
under the challenger's key: every well-formed query `(m₀, m₁)` is answered with a fresh
`c ←R E(k, m_b)`; malformed queries with the empty word. -/
noncomputable def cpaOracle (p : Cipher.Params) (encK : List Bool → PMF (List Bool)) (b : Bool) :
    Fin 1 × List Bool → StateT Unit PMF (List Bool) := fun q s =>
  match lorPair p b q.2 with
  | some m => (encK m).map fun c => (c, s)
  | none => PMF.pure ([], s)

/-- Experiment `b` of Attack Game 5.2 for the encryption algorithm `encWith k m = E(k, m)`:
`k ←R K`, then the adversary runs on `(1^λ, 1^ℓ, msgLens)` against the challenger. -/
noncomputable def cpaExp (p : Cipher.Params) (encWith : List Bool → List Bool → PMF (List Bool))
    (b : Bool) (A : Machine 1) : PMF (List Bool × Unit) :=
  (uniformWord p.keyLen).bind fun k => A.runWith (cpaOracle p (encWith k) b) (paramsWord p) ()

/-- CPA security with `λ` bits (Definition 5.2) of the encryption algorithm `encWith`: every
adversary has `cost / CPAadv² ≥ 2^λ`. -/
def CPASecureFor (p : Cipher.Params) (encWith : List Bool → List Bool → PMF (List Bool)) : Prop :=
  ∀ A : Machine 1,
    IndistBits p.secBits A.cost (outputsOne (cpaExp p encWith false A))
      (outputsOne (cpaExp p encWith true A))

/-- CPA security with `λ` bits (Definition 5.2) of a cipher. -/
def CPASecure (p : Cipher.Params) (impl : Impl Cipher.sig) : Prop :=
  CPASecureFor p (Cipher.enc p impl)

/-! ### Sanity -/

/-- `decodeArgs` inverts `encodeTuple`. -/
theorem decodeArgs_encodeTuple (xs : List (List Bool)) :
    decodeArgs xs.length (encodeTuple xs) = some xs := by
  have h : ∃ ys : List (List Bool), ys.length = xs.length ∧ encodeTuple ys = encodeTuple xs :=
    ⟨xs, rfl, rfl⟩
  unfold decodeArgs
  rw [dite_eq_left h]
  exact congrArg some (encodeTuple_injective (Classical.choose_spec h).2)

/-- A pair of messages of the same length is a valid query, and selects `m_b`. -/
theorem lorPair_encodeTuple (p : Cipher.Params) (b : Bool) (m₀ m₁ : List Bool)
    (h₀ : IsMsg p m₀) (h₁ : IsMsg p m₁) (hl : m₀.length = m₁.length) :
    lorPair p b (encodeTuple [m₀, m₁]) = some (if b then m₁ else m₀) := by
  have hd := decodeArgs_encodeTuple [m₀, m₁]
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd] at hd
  unfold lorPair
  rw [hd]
  simp [h₀, h₁, hl]

end CPACipher

/-- A CPA-secure cipher at the parameters `p`: correctness (`0`) and CPA security (`1`). -/
def CPACipher (p : Cipher.Params) : Primitive where
  Params := Cipher.Params
  params := p
  encodeParams := Cipher.paramsWord
  Alg := Cipher.Alg
  sig := Cipher.sig
  PropIndex := Fin 2
  prop i p impl := if i = 0 then Cipher.Correct p impl else CPACipher.CPASecure p impl
  cost _ impl := Cipher.cost impl

end Foundations
