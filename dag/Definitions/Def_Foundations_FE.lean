import Definitions.Def_Foundations_Game

/-!
# Functional encryption: semantic security and robustness

Boneh–Shoup, *A Graduate Course in Applied Cryptography* (v0.6), Section 15.7: a functional
encryption scheme `FE = (S, G, E, D)` for a functionality `F : 𝓕 × M → Y` with `⊥ ∈ Y`
(Definition 15.13, p. 658–659). Two primitives share its syntax and its correctness:

* `FE F p`: correctness and **semantic security** (Attack Game 15.9, p. 660–661, and
  Definition 15.14, p. 661);
* `RobustFE F p`: correctness, semantic security and **robustness** (Definition 15.15, p. 661).

**Functionalities.** A `Functionality` is the book's `F : 𝓕 × M → Y`, fixed outside the
primitive as the relation of `Def_WE` is: the function identifiers `𝓕` and the messages `M` with
injective encodings as words, the values `Y \ {⊥}` with an injective encoding, the function
`F f m : Option Y` (`none` is `⊥`), the null function identifier `ε ∈ 𝓕` (p. 660, "The null
functional key"; it captures what every ciphertext may leak, for example `F(ε, m) = len(m)`), and
the description given to the algorithms. For public-key encryption (Example 15.1) `𝓕 = {I, ε}`;
for IBE (Example 15.2) `𝓕 = ID ∪ {ε}`.

**Algorithms.**

| Algorithm | Inputs | Outputs | Randomized |
| --- | --- | --- | --- |
| `S` | | `mpk`, `msk` | yes |
| `G` | `msk`, `f` | `sk_f` | yes |
| `E` | `mpk`, `m` | `c` | yes |
| `D` | `sk_f`, `c` | `u` | no |

Each receives first the parameters `(1^λ, desc)`. `f` and `m` are given in the encodings of the
functionality. **Output of `D`.** `D` outputs "either a quantity in `Y`, or a special reject value
that is not in `Y`". We fix: a word that starts with `false` is `reject` (canonically `[false]`);
the word `true :: encY y` is the value `y ∈ Y \ {⊥}`; every other word (for example `[]` or `[true]`)
is a value of `Y` that is none of the `y ∈ Y \ {⊥}`, that is, `⊥`. (`D` is "free to output whatever
it wants" when `F(f, m) = ⊥`, so the encoding of `⊥` is never read.)

**Propositions.**

1. `Correct` (Definition 15.13): for every `(mpk, msk)` that `S` may output, every `m ∈ M` and
   every `f ∈ 𝓕` with `F(f, m) = y ≠ ⊥`, `Pr[D(G(msk, f), E(mpk, m)) = y] = 1`.
2. `SemanticallySecure` with `λ` bits (Attack Game 15.9): in Experiment `b` the challenger runs
   `(mpk, msk) ← S()` and `sk_ε ← G(msk, ε)`; the adversary `A : Machine 2` gets
   `(params, mpk, sk_ε)`. On channel `keyOp` it sends key queries `f ∈ 𝓕`, answered with
   `G(msk, f)`; on channel `encOp` one encryption query `(m₀, m₁) ∈ M²`, answered with
   `E(mpk, m_b)`. Query restriction: `f(m₀) = f(m₁)` for every `f` in the set `S` of key queries
   together with `ε`. Every adversary has `2^λ · SSadv[A, FE]² ≤ cost A`.
3. `Robust` (Definition 15.15): for every `(mpk, msk)` that `S` may output and every ciphertext
   `c` (every word), there is `m ∈ M` such that for every `f ∈ 𝓕`, every `sk_f` that `G(msk, f)`
   may output, if `F(f, m) = y ≠ ⊥` and `D(sk_f, c) ≠ reject`, then `D(sk_f, c) = y`.

**Modelling choices.**

* As for IBE, the challenger enforces the restrictions on the adversary: a second encryption
  query, an encryption query `(m₀, m₁)` with `f(m₀) ≠ f(m₁)` for `ε` or for an `f` already
  key-queried, and (after the encryption query) a key query for `f` with `f(m₀) ≠ f(m₁)` are
  answered with the empty word and change nothing. So are malformed queries (words that encode no
  function identifier, no message, or no pair). `f(m₀) = f(m₁)` compares values of `Y`, `⊥`
  included. An adversary that violates the restriction behaves as one that does not and simulates
  the empty answers, so the class of adversaries is the book's.
* The ciphertext space `C` is the implementation's; `Robust` quantifies over every word, as a
  ciphertext an adversary may construct.
* Remark 15.13 notes that Definition 15.14 is adequate only for "simple functionalities that do not
  involve computational hardness"; the primitive is the book's definition nonetheless.

**Parameter conditions.** If `M` is empty, `Correct` is vacuous and no encryption query is
well formed, so every implementation of `FE F p` is an instance (while `Robust` fails: it asks for
some `m ∈ M`). If `F(ε, ·)` separates all messages, only queries `(m, m)` are allowed and security
is trivial. The instantiation must take `M` nonempty and `ε` leaking little (typically the length).

**Cost.** The steps of one run each of `S`, `G`, `E` and `D` at their worst case, plus the
description length of each machine.

**Future work: pairing assumptions.** The pairing-based schemes of Section 15.7.1 rest on
co-CDH (Definition 15.3, p. 628), `d`-CDH (Definition 15.7) and decision BDH (Definition 15.12,
p. 650). They are not stated here. An honest `SigabaNeo.Assumption` needs a concrete pairing
`e : G₀ × G₁ → G_T` (groups of points of an elliptic curve over `F_p` and `F_{p^k}`, extension
field and twist arithmetic, Miller's algorithm) and a security function from the attacks on
it (generic `√q`, and the MOV transfer of DL to `G_T ⊆ F_{p^k}^*` with the NFS family, as in
`Def_Foundations_DLog_Estimate`). Parametrizing by an abstract bilinear map given as data is not
honest: the data could make DL easy in `G_T` (for example `G_T = (ℤ_q, +)` with a bilinear `e`),
and no decidable validity condition rules that out, so a security function such as `⌊log₂ √q⌋`
would be a false claim (see also the note in `Def_Foundations_DLog`).
-/

namespace Foundations

open SigabaNeo

namespace FE

/-- A functionality `F : 𝓕 × M → Y` with `⊥ ∈ Y` and a null function identifier `ε ∈ 𝓕`. -/
structure Functionality where
  /-- The function identifiers `𝓕`. -/
  Fn : Type
  /-- The messages `M`. -/
  Msg : Type
  /-- The values `Y \ {⊥}`. -/
  Val : Type
  /-- The encoding of function identifiers. -/
  encFn : Fn ↪ List Bool
  /-- The encoding of messages. -/
  encMsg : Msg ↪ List Bool
  /-- The encoding of values. -/
  encVal : Val ↪ List Bool
  /-- `F(f, m)`, `none` being `⊥`. -/
  F : Fn → Msg → Option Val
  /-- The null function identifier `ε`. -/
  null : Fn
  /-- The description given to the algorithms. -/
  desc : List Bool

/-- The parameters of a functional encryption scheme. -/
structure Params where
  /-- `λ`: the bits of security. -/
  secBits : ℕ

/-- The algorithms: `S` (`0`), `G` (`1`), `E` (`2`) and `D` (`3`). -/
abbrev Alg := Fin 4

/-- `S`, the algorithm `0`. -/
def Alg.setup : Alg := 0

/-- `G`, the algorithm `1`. -/
def Alg.keyGen : Alg := 1

/-- `E`, the algorithm `2`. -/
def Alg.enc : Alg := 2

/-- `D`, the algorithm `3`. -/
def Alg.dec : Alg := 3

/-- The signatures of the algorithms. -/
def sig (a : Alg) : AlgSig :=
  if a = Alg.setup then
    { name := "S", inputs := [], outputs := ["mpk", "msk"], randomized := true }
  else if a = Alg.keyGen then
    { name := "G", inputs := ["msk", "f"], outputs := ["sk_f"], randomized := true }
  else if a = Alg.enc then
    { name := "E", inputs := ["mpk", "m"], outputs := ["c"], randomized := true }
  else
    { name := "D", inputs := ["sk_f", "c"], outputs := ["u"], randomized := false }

variable (F : Functionality)

/-- The encoded parameters given to every algorithm: `(1^λ, desc)`. -/
def paramsWord (p : Params) : List Bool :=
  encodeTuple [unary p.secBits, F.desc]

/-- The output word of `D` that stands for the value `y ∈ Y \ {⊥}`: `true :: encY y`. -/
def encValue (y : F.Val) : List Bool := true :: F.encVal y

/-- An output word of `D` is `reject`: it starts with `false`. -/
def IsReject (w : List Bool) : Prop := w.head? = some false

section Algorithms

variable (p : Params) (impl : Impl sig)

/-- `S()`: the law of `(mpk, msk)`. -/
noncomputable def setup : PMF (List Bool × List Bool) :=
  out2 impl Alg.setup (paramsWord F p) []

/-- `G(msk, f)`: the law of `sk_f`. -/
noncomputable def keyGen (msk : List Bool) (f : F.Fn) : PMF (List Bool) :=
  out1 impl Alg.keyGen (paramsWord F p) [msk, F.encFn f]

/-- `E(mpk, m)`: the law of the ciphertext. -/
noncomputable def enc (mpk : List Bool) (m : F.Msg) : PMF (List Bool) :=
  out1 impl Alg.enc (paramsWord F p) [mpk, F.encMsg m]

/-- `D(sk_f, c)`: the law of its output word (a point mass: `D` is deterministic). -/
noncomputable def dec (sk c : List Bool) : PMF (List Bool) :=
  out1 impl Alg.dec (paramsWord F p) [sk, c]

/-- The law of `D(G(msk, f), E(mpk, m))`. -/
noncomputable def decryptLaw (mpk msk : List Bool) (f : F.Fn) (m : F.Msg) : PMF (List Bool) :=
  (keyGen F p impl msk f).bind fun sk => (enc F p impl mpk m).bind (dec F p impl sk)

end Algorithms

/-- Correctness (Definition 15.13): for every master key pair `S` may output, every message `m`
and every function identifier `f` with `F(f, m) = y ≠ ⊥`, `D(G(msk, f), E(mpk, m)) = y` with
probability `1`. -/
def Correct (p : Params) (impl : Impl sig) : Prop :=
  ∀ keys ∈ (setup F p impl).support, ∀ (f : F.Fn) (m : F.Msg) (y : F.Val),
    F.F f m = some y → decryptLaw F p impl keys.1 keys.2 f m (encValue F y) = 1

/-- Robustness (Definition 15.15): for every master key pair `S` may output and every ciphertext
`c`, some message `m` explains every non-`reject` decryption of `c`: for every `f`, every key
`sk_f` that `G(msk, f)` may output, if `F(f, m) = y ≠ ⊥` then `D(sk_f, c)` is `reject` or `y`. -/
def Robust (p : Params) (impl : Impl sig) : Prop :=
  ∀ keys ∈ (setup F p impl).support, ∀ c : List Bool, ∃ m : F.Msg,
    ∀ (f : F.Fn), ∀ sk ∈ (keyGen F p impl keys.2 f).support, ∀ y : F.Val, F.F f m = some y →
      ∀ u ∈ (dec F p impl sk c).support, IsReject u ∨ u = encValue F y

/-! ### Attack Game 15.9 -/

/-- The key query channel. -/
def keyOp : Fin 2 := 0

/-- The encryption query channel. -/
def encOp : Fin 2 := 1

/-- The state of the challenger of Attack Game 15.9. -/
structure GameState where
  /-- The function identifiers of the key queries answered so far. -/
  keyed : List F.Fn := []
  /-- The encryption query `(m₀, m₁)`, once answered. -/
  challenge : Option (F.Msg × F.Msg) := none

/-- `f(m₀) = f(m₁)`: the function identifier `f` does not separate the two messages. -/
def Agrees (f : F.Fn) (m₀ m₁ : F.Msg) : Prop := F.F f m₀ = F.F f m₁

/-- A key query for `f` is allowed in the state `s`: there is no encryption query yet, or `f` does
not separate its two messages. -/
def KeyAllowed (s : GameState F) (f : F.Fn) : Prop :=
  ∀ ms ∈ s.challenge, Agrees F f ms.1 ms.2

/-- An encryption query `(m₀, m₁)` is allowed in the state `s`: none was answered yet, and neither
`ε` nor a key-queried `f` separates `m₀` from `m₁`. -/
def EncAllowed (s : GameState F) (m₀ m₁ : F.Msg) : Prop :=
  s.challenge = none ∧ ∀ f ∈ F.null :: s.keyed, Agrees F f m₀ m₁

open Classical in
/-- The challenger of Experiment `b` with the master keys `(mpk, msk)`. An allowed key query `f`
is answered with `G(msk, f)`; the allowed encryption query `(m₀, m₁)` with `E(mpk, m_b)`. Other
queries are answered with the empty word and change nothing. -/
noncomputable def ssOracle (p : Params) (impl : Impl sig) (b : Bool) (mpk msk : List Bool) :
    Fin 2 × List Bool → StateT (GameState F) PMF (List Bool) := fun q s =>
  if q.1 = keyOp then
    match decodeBy F.encFn q.2 with
    | some f =>
      if KeyAllowed F s f then
        (keyGen F p impl msk f).map fun sk => (sk, { s with keyed := s.keyed ++ [f] })
      else PMF.pure ([], s)
    | none => PMF.pure ([], s)
  else
    match decodeArgs 2 q.2 with
    | some [w₀, w₁] =>
      match decodeBy F.encMsg w₀, decodeBy F.encMsg w₁ with
      | some m₀, some m₁ =>
        if EncAllowed F s m₀ m₁ then
          (enc F p impl mpk (if b then m₁ else m₀)).map fun c =>
            (c, { s with challenge := some (m₀, m₁) })
        else PMF.pure ([], s)
      | _, _ => PMF.pure ([], s)
    | _ => PMF.pure ([], s)

/-- Experiment `b` of Attack Game 15.9: `(mpk, msk) ← S()`, `sk_ε ← G(msk, ε)`, then the adversary
runs on `(params, mpk, sk_ε)` against the challenger. -/
noncomputable def ssExp (p : Params) (impl : Impl sig) (b : Bool) (A : Machine 2) :
    PMF (List Bool × GameState F) :=
  (setup F p impl).bind fun keys =>
    (keyGen F p impl keys.2 F.null).bind fun skε =>
      A.runWith (ssOracle F p impl b keys.1 keys.2)
        (encodeTuple [paramsWord F p, keys.1, skε]) {}

/-- Semantic security with `λ` bits (Definition 15.14): every adversary has
`cost / SSadv² ≥ 2^λ`. -/
def SemanticallySecure (p : Params) (impl : Impl sig) : Prop :=
  ∀ A : Machine 2,
    IndistBits p.secBits A.cost (outputsOne (ssExp F p impl false A))
      (outputsOne (ssExp F p impl true A))

/-- The cost: one run each of `S`, `G`, `E` and `D` at their worst-case steps, plus the
description length of each machine. -/
def cost (impl : Impl sig) : ℕ :=
  (impl.machine Alg.setup).time + (impl.machine Alg.keyGen).time +
    (impl.machine Alg.enc).time + (impl.machine Alg.dec).time +
    ((impl.machine Alg.setup).descLen + (impl.machine Alg.keyGen).descLen +
      (impl.machine Alg.enc).descLen + (impl.machine Alg.dec).descLen)

/-! ### Sanity lemmas -/

/-- The canonical `reject` word is `reject`, and no value is. -/
theorem isReject_false : IsReject [false] := rfl

/-- The word standing for a value is not `reject`. -/
theorem not_isReject_encValue (y : F.Val) : ¬ IsReject (encValue F y) := by
  simp [IsReject, encValue]

/-- The words of distinct values are distinct, so correctness pins the value down. -/
theorem encValue_injective : Function.Injective (encValue F) := fun y y' h => by
  simp only [encValue, List.cons.injEq, true_and] at h
  exact F.encVal.injective h

/-- In the initial state, the encryption query `(m, m)` is allowed (so the game is not vacuous
when `M` is nonempty). -/
theorem encAllowed_diag (m : F.Msg) : EncAllowed F {} m m :=
  ⟨rfl, fun _ _ => rfl⟩

end FE

/-- A semantically secure functional encryption scheme for `F` at the parameters `p`:
correctness (`0`) and semantic security (Definition 15.14, `1`). -/
def FE (F : FE.Functionality) (p : FE.Params) : Primitive where
  Params := FE.Params
  params := p
  encodeParams := FE.paramsWord F
  Alg := FE.Alg
  sig := FE.sig
  PropIndex := Fin 2
  prop i p impl := if i = 0 then FE.Correct F p impl else FE.SemanticallySecure F p impl
  cost _ impl := FE.cost impl

/-- A robust, semantically secure functional encryption scheme for `F` at the parameters `p`:
correctness (`0`), semantic security (`1`) and robustness (Definition 15.15, `2`). -/
def RobustFE (F : FE.Functionality) (p : FE.Params) : Primitive where
  Params := FE.Params
  params := p
  encodeParams := FE.paramsWord F
  Alg := FE.Alg
  sig := FE.sig
  PropIndex := Fin 3
  prop i p impl :=
    if i = 0 then FE.Correct F p impl
    else if i = 1 then FE.SemanticallySecure F p impl
    else FE.Robust F p impl
  cost _ impl := FE.cost impl

end Foundations
