import Definitions.Def_Foundations_Game

/-!
# Signcryption: ciphertext integrity and CCA security

Boneh–Shoup, *A Graduate Course in Applied Cryptography* (v0.6), Section 13.7: a signcryption
scheme `SC = (G, E, D)` defined over `(M, C, I)` (Definition 13.5, p. 550). The primitive
`Signcryption p` is a **secure** signcryption scheme (Definition 13.8, p. 553): it is correct,
provides **signcryption ciphertext integrity** (Attack Game 13.5, p. 551, and Definition 13.6,
p. 552) and is **CCA secure** (Attack Game 13.6, p. 552, and Definition 13.7, p. 553).

**Spaces.** The identity space `I` is the set of words whose length lies in `idLens`, and the
message space `M` the set of words whose length lies in `msgLens`. Keys and ciphertexts are the
implementation's.

**Algorithms.**

| Algorithm | Inputs | Outputs | Randomized |
| --- | --- | --- | --- |
| `G` | | `pk`, `sk` | yes |
| `E` | `sk_S`, `id_S`, `pk_R`, `id_R`, `m` | `c` | yes |
| `D` | `pk_S`, `id_S`, `sk_R`, `id_R`, `c` | `m` | no |

Each receives first the parameters `(1^λ, idLens, msgLens)`. `D` outputs a word; an output that
is not a message is the book's `reject`.

**Propositions.**

1. `Correct` (Definition 13.5): for all `(pk_S, sk_S)`, `(pk_R, sk_R)` that `G` may output, all
   `id_S, id_R ∈ I` and all `m ∈ M`,
   `Pr[D(pk_S, id_S, sk_R, id_R, E(sk_S, id_S, pk_R, id_R, m)) = m] = 1`.
2. `CiphertextIntegrity` with `λ` bits (Attack Game 13.5): the adversary `A : Machine 4` first
   sends two distinct identities `(id_S, id_R)` on channel `0`; the challenger runs `G` twice and
   answers `(pk_S, pk_R)`. Then it issues `S → R` encryption queries `m` (channel `1`, answered
   with `E(sk_S, id_S, pk_R, id_R, m)`), and `X → Y` encryption and decryption queries
   (channels `2` and `3`, see below). Its output word is the candidate forgery `c'`. It wins if
   `c'` is not an answer to an `S → R` encryption query and `D(pk_S, id_S, sk_R, id_R, c')` is a
   message. Every adversary has `2^λ · SCIadv[A, SC] ≤ cost A`.
3. `CCASecure` with `λ` bits (Attack Game 13.6): in Experiment `b` the adversary
   `A : Machine 5` selects `(id_S, id_R)` as above (channel `0`); `S → R` encryption queries are
   pairs `(m₀, m₁)` of equal-length messages, answered with `E(sk_S, id_S, pk_R, id_R, m_b)`
   (channel `1`); `S → R` decryption queries `ĉ` that are not answers of `S → R` encryption
   queries are answered with `D(pk_S, id_S, sk_R, id_R, ĉ)` (channel `2`); `X → Y` encryption
   and decryption queries as in Attack Game 13.5 (channels `3` and `4`). Every adversary has
   `2^λ · SCCAadv[A, SC]² ≤ cost A`.

`X → Y` queries: an encryption query `(id_X, id_Y, pk_Y, m)` with `id_X ∈ {id_S, id_R}`,
`id_Y ∈ I`, `(id_X, id_Y) ≠ (id_S, id_R)` and `m ∈ M` is answered with
`E(sk_X, id_X, pk_Y, id_Y, m)`; a decryption query `(id_X, id_Y, pk_X, ĉ)` with
`id_Y ∈ {id_S, id_R}`, `id_X ∈ I` and `(id_X, id_Y) ≠ (id_S, id_R)` is answered with
`D(pk_X, id_X, sk_Y, id_Y, ĉ)`.

**Parameter conditions.** The games need two distinct identities and a message: if `I` has fewer
than two elements (`idLens = ∅` or `idLens = {0}`) or `msgLens = ∅`, ciphertext integrity cannot
be won and the two CCA experiments have the same law, so every implementation is secure. The
instantiation must take `|I| ≥ 2` (some positive length in `idLens`) and `M ≠ ∅`.

**Cost.** A cold start of one sender–receiver pair: the steps of two runs of `G` (the sender's and
the receiver's key pairs) and one run each of `E` and `D` at their worst case, plus the description
length of each machine (counted once).

**Modelling choices.**

* The identity selection is a query whose answer is `encodeTuple [pk_S, pk_R]`; queries before
  it, a second selection, and malformed or forbidden queries (identities not in `I` or equal,
  messages not in `M` or of different lengths, `X → Y` queries with `(id_X, id_Y) = (id_S, id_R)`
  or with no honest party in the required role, `S → R` decryption of a challenge ciphertext) are
  answered with the empty word and change nothing. An adversary that never selects loses
  Attack Game 13.5.
* `reject` is any output of `D` that is not a message, so a forgery is valid exactly when `D`
  outputs a message.
* The candidate forgery `c'` of Attack Game 13.5 is the adversary's output word itself;
  "`c'` is not among the responses to an `S → R` encryption query" is part of the winning
  condition.
* The ciphertext integrity adversary has the four channels of Attack Game 13.5 (no `S → R`
  decryption channel), so its description length is that of a machine for that game.
-/

namespace Foundations

open SigabaNeo

namespace Signcryption

/-- The parameters of a signcryption scheme. -/
structure Params where
  /-- `λ`: the bits of security of ciphertext integrity and CCA security. -/
  secBits : ℕ
  /-- The identity space: the words whose length is in `idLens`. -/
  idLens : Finset ℕ
  /-- The message space: the words whose length is in `msgLens`. -/
  msgLens : Finset ℕ

/-- The algorithms: `G` (`0`), `E` (`1`) and `D` (`2`). -/
abbrev Alg := Fin 3

/-- `G`, the algorithm `0`. -/
def Alg.keyGen : Alg := 0

/-- `E`, the algorithm `1`. -/
def Alg.enc : Alg := 1

/-- `D`, the algorithm `2`. -/
def Alg.dec : Alg := 2

/-- The signatures of the algorithms. -/
def sig (a : Alg) : AlgSig :=
  if a = Alg.keyGen then
    { name := "G", inputs := [], outputs := ["pk", "sk"], randomized := true }
  else if a = Alg.enc then
    { name := "E", inputs := ["sk_S", "id_S", "pk_R", "id_R", "m"], outputs := ["c"],
      randomized := true }
  else
    { name := "D", inputs := ["pk_S", "id_S", "sk_R", "id_R", "c"], outputs := ["m"],
      randomized := false }

/-- The encoded parameters given to every algorithm: `(1^λ, idLens, msgLens)`. -/
def paramsWord (p : Params) : List Bool :=
  encodeTuple [unary p.secBits, encFinset p.idLens, encFinset p.msgLens]

/-- `id` is an identity: its length is in `idLens`. -/
def IsId (p : Params) (id : List Bool) : Prop := HasLen p.idLens id

instance (p : Params) (id : List Bool) : Decidable (IsId p id) :=
  inferInstanceAs (Decidable (HasLen p.idLens id))

/-- `m` is a message: its length is in `msgLens`. -/
def IsMsg (p : Params) (m : List Bool) : Prop := HasLen p.msgLens m

instance (p : Params) (m : List Bool) : Decidable (IsMsg p m) :=
  inferInstanceAs (Decidable (HasLen p.msgLens m))

section Algorithms

variable (p : Params) (impl : Impl sig)

/-- `G()`: the law of `(pk, sk)`. -/
noncomputable def keyGen : PMF (List Bool × List Bool) :=
  out2 impl Alg.keyGen (paramsWord p) []

/-- `E(sk_S, id_S, pk_R, id_R, m)`: the law of the ciphertext. -/
noncomputable def enc (skS idS pkR idR m : List Bool) : PMF (List Bool) :=
  out1 impl Alg.enc (paramsWord p) [skS, idS, pkR, idR, m]

/-- `D(pk_S, id_S, sk_R, id_R, c)`: the law of its output (a point mass: `D` is deterministic). -/
noncomputable def dec (pkS idS skR idR c : List Bool) : PMF (List Bool) :=
  out1 impl Alg.dec (paramsWord p) [pkS, idS, skR, idR, c]

/-- The law of `D(pk_S, id_S, sk_R, id_R, E(sk_S, id_S, pk_R, id_R, m))`. -/
noncomputable def decryptLaw (pkS skS idS pkR skR idR m : List Bool) : PMF (List Bool) :=
  (enc p impl skS idS pkR idR m).bind (dec p impl pkS idS skR idR)

end Algorithms

/-- Correctness (Definition 13.5): a ciphertext generated by `E` decrypts to its message with
probability `1`, for all key pairs `G` may output, all identities and all messages. -/
def Correct (p : Params) (impl : Impl sig) : Prop :=
  ∀ kS ∈ (keyGen p impl).support, ∀ kR ∈ (keyGen p impl).support,
    ∀ idS idR m : List Bool, IsId p idS → IsId p idR → IsMsg p m →
      decryptLaw p impl kS.1 kS.2 idS kR.1 kR.2 idR m m = 1

/-! ### The challenger of Attack Games 13.5 and 13.6 -/

open Classical in
/-- The answer to a decryption query: `true :: m` when `D` output a message `m ∈ M`, and the single
canonical reject word `[false]` for every other output. The book's decryption oracle returns a
message or the single symbol `reject`, so nothing else of `D`'s output word reaches the
adversary. -/
noncomputable def decAnswer (p : Params) (m : List Bool) : List Bool :=
  if IsMsg p m then true :: m else [false]

/-- The identity selection channel (answered with `(pk_S, pk_R)`). -/
def selectOp : Fin 5 := 0

/-- The `S → R` encryption query channel. -/
def srEncOp : Fin 5 := 1

/-- The `S → R` decryption query channel (Attack Game 13.6 only). -/
def srDecOp : Fin 5 := 2

/-- The `X → Y` encryption query channel. -/
def xyEncOp : Fin 5 := 3

/-- The `X → Y` decryption query channel. -/
def xyDecOp : Fin 5 := 4

/-- The state of the challenger. -/
structure GameState where
  /-- The selected identities `(id_S, id_R)`, once selected. -/
  ids : Option (List Bool × List Bool) := none
  /-- The sender's key pair `(pk_S, sk_S)`. -/
  keyS : List Bool × List Bool := ([], [])
  /-- The receiver's key pair `(pk_R, sk_R)`. -/
  keyR : List Bool × List Bool := ([], [])
  /-- The answers to the `S → R` encryption queries. -/
  srCts : List (List Bool) := []

/-- The challenger. In Attack Game 13.5 (`cca = false`) an `S → R` encryption query is a message
`m`, answered with `E(sk_S, id_S, pk_R, id_R, m)`, and `S → R` decryption queries are not
answered; in Experiment `b` of Attack Game 13.6 (`cca = true`) it is a pair `(m₀, m₁)` of
equal-length messages, answered with `E(sk_S, id_S, pk_R, id_R, m_b)`. -/
noncomputable def oracle (p : Params) (impl : Impl sig) (cca b : Bool) :
    Fin 5 × List Bool → StateT GameState PMF (List Bool) := fun q s =>
  if q.1 = selectOp then
    match s.ids, decodeArgs 2 q.2 with
    | none, some [idS, idR] =>
      if IsId p idS ∧ IsId p idR ∧ idS ≠ idR then
        (keyGen p impl).bind fun kS => (keyGen p impl).map fun kR =>
          (encodeTuple [kS.1, kR.1], { s with ids := some (idS, idR), keyS := kS, keyR := kR })
      else PMF.pure ([], s)
    | _, _ => PMF.pure ([], s)
  else
    match s.ids with
    | none => PMF.pure ([], s)
    | some (idS, idR) =>
      if q.1 = srEncOp then
        let m? : Option (List Bool) :=
          if cca then
            match decodeArgs 2 q.2 with
            | some [m₀, m₁] =>
              if IsMsg p m₀ ∧ IsMsg p m₁ ∧ m₀.length = m₁.length then
                some (if b then m₁ else m₀)
              else none
            | _ => none
          else if IsMsg p q.2 then some q.2 else none
        match m? with
        | some m =>
          (enc p impl s.keyS.2 idS s.keyR.1 idR m).map fun c =>
            (c, { s with srCts := s.srCts ++ [c] })
        | none => PMF.pure ([], s)
      else if q.1 = srDecOp then
        if cca = true ∧ q.2 ∉ s.srCts then
          (dec p impl s.keyS.1 idS s.keyR.2 idR q.2).map fun m => (decAnswer p m, s)
        else PMF.pure ([], s)
      else if q.1 = xyEncOp then
        match decodeArgs 4 q.2 with
        | some [idX, idY, pkY, m] =>
          if (idX = idS ∨ idX = idR) ∧ IsId p idY ∧ (idX, idY) ≠ (idS, idR) ∧ IsMsg p m then
            (enc p impl (if idX = idS then s.keyS.2 else s.keyR.2) idX pkY idY m).map
              fun c => (c, s)
          else PMF.pure ([], s)
        | _ => PMF.pure ([], s)
      else
        match decodeArgs 4 q.2 with
        | some [idX, idY, pkX, c] =>
          if (idY = idS ∨ idY = idR) ∧ IsId p idX ∧ (idX, idY) ≠ (idS, idR) then
            (dec p impl pkX idX (if idY = idS then s.keyS.2 else s.keyR.2) idY c).map
              fun m => (decAnswer p m, s)
          else PMF.pure ([], s)
        | _ => PMF.pure ([], s)

/-! ### Attack Game 13.5 -/

/-- The channels of the ciphertext integrity adversary (selection, `S → R` encryption, `X → Y`
encryption, `X → Y` decryption) as channels of the challenger. -/
def ciChannel (i : Fin 4) : Fin 5 :=
  if i = 0 then selectOp else if i = 1 then srEncOp else if i = 2 then xyEncOp else xyDecOp

/-- The outcome of Attack Game 13.5: the candidate forgery `c'`, the final state of the
challenger, and the output of `D(pk_S, id_S, sk_R, id_R, c')` (empty if no identities were
selected). -/
abbrev CIOutcome := List Bool × GameState × List Bool

/-- The experiment of Attack Game 13.5. -/
noncomputable def ciExp (p : Params) (impl : Impl sig) (A : Machine 4) : PMF CIOutcome :=
  (A.runWith (fun q => oracle p impl false false (ciChannel q.1, q.2)) (paramsWord p) {}).bind
    fun r =>
      match r.2.ids with
      | some (idS, idR) =>
        (dec p impl r.2.keyS.1 idS r.2.keyR.2 idR r.1).map fun m => (r.1, r.2, m)
      | none => PMF.pure (r.1, r.2, [])

/-- The adversary wins Attack Game 13.5: identities were selected, `c'` is not the answer to an
`S → R` encryption query, and `D` accepts it (outputs a message). -/
def CIWins (p : Params) (o : CIOutcome) : Prop :=
  o.2.1.ids.isSome = true ∧ o.1 ∉ o.2.1.srCts ∧ IsMsg p o.2.2

/-- Ciphertext integrity with `λ` bits (Definition 13.6): every adversary has
`cost / SCIadv ≥ 2^λ`. -/
def CiphertextIntegrity (p : Params) (impl : Impl sig) : Prop :=
  ∀ A : Machine 4, WinBits p.secBits A.cost (prob (ciExp p impl A) (CIWins p))

/-! ### Attack Game 13.6 -/

/-- Experiment `b` of Attack Game 13.6. -/
noncomputable def ccaExp (p : Params) (impl : Impl sig) (b : Bool) (A : Machine 5) :
    PMF (List Bool × GameState) :=
  A.runWith (oracle p impl true b) (paramsWord p) {}

/-- CCA security with `λ` bits (Definition 13.7): every adversary has `cost / SCCAadv² ≥ 2^λ`. -/
def CCASecure (p : Params) (impl : Impl sig) : Prop :=
  ∀ A : Machine 5,
    IndistBits p.secBits A.cost (outputsOne (ccaExp p impl false A))
      (outputsOne (ccaExp p impl true A))

/-- The cost of a cold start of one sender–receiver pair: two runs of `G` (the sender's and the
receiver's independent key pairs) and one run each of `E` and `D`, at their worst-case steps, plus
the description length of each machine (counted once). -/
def cost (impl : Impl sig) : ℕ :=
  2 * (impl.machine Alg.keyGen).time + (impl.machine Alg.enc).time +
    (impl.machine Alg.dec).time +
    ((impl.machine Alg.keyGen).descLen + (impl.machine Alg.enc).descLen +
      (impl.machine Alg.dec).descLen)

/-! ### Sanity lemmas -/

/-- The ciphertext integrity adversary's channels are the four channels of Attack Game 13.5:
the `S → R` decryption channel is never used. -/
theorem ciChannel_ne_srDecOp (i : Fin 4) : ciChannel i ≠ srDecOp := by
  unfold ciChannel selectOp srEncOp xyEncOp xyDecOp srDecOp
  split_ifs <;> decide

/-- Replaying an answer of an `S → R` encryption query never wins Attack Game 13.5. -/
theorem not_ciWins_replay (p : Params) (o : CIOutcome) (h : o.1 ∈ o.2.1.srCts) :
    ¬ CIWins p o := fun hw => hw.2.1 h

end Signcryption

/-- A secure signcryption scheme (Definition 13.8) at the parameters `p`: correctness (`0`),
ciphertext integrity (Definition 13.6, `1`) and CCA security (Definition 13.7, `2`). -/
def Signcryption (p : Signcryption.Params) : Primitive where
  Params := Signcryption.Params
  params := p
  encodeParams := Signcryption.paramsWord
  Alg := Signcryption.Alg
  sig := Signcryption.sig
  PropIndex := Fin 3
  prop i p impl :=
    if i = 0 then Signcryption.Correct p impl
    else if i = 1 then Signcryption.CiphertextIntegrity p impl
    else Signcryption.CCASecure p impl
  cost _ impl := Signcryption.cost impl

end Foundations
