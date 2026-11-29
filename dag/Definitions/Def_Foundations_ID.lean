import Definitions.Def_Foundations_Game

/-!
# Identification protocols

Boneh–Shoup, *A Graduate Course in Applied Cryptography* (v0.6), Chapter 18: an identification
protocol `I = (G, P, V)` (Definition 18.1, p. 719) and its security against

* direct attacks (Attack Game 18.1 and Definition 18.2, p. 720): `IDDirect p`;
* eavesdropping attacks (Attack Game 18.2 and Definition 18.6, pp. 733–734): `IDEavesdrop p`;
* eavesdropping attacks with a secret `vk` (Definition 18.7, p. 734): `IDWeakEavesdrop p`;
* active attacks (Attack Game 18.3 and Definition 18.8, p. 739): `IDActive p`;
* active attacks with a secret `vk` (Definition 18.9, p. 740): `IDWeakActive p`.

**Round structure.** Definition 18.1 lets `P` and `V` be arbitrary interactive algorithms; a
primitive needs a fixed list of algorithms, so the interaction is fixed to **three moves**: the
prover sends a commitment `t`, the verifier answers a challenge `c`, the prover sends a response
`z`, and the verifier decides. This covers every stateless protocol of Chapters 18 and 19: the
password protocols (Section 18.3; one move: `t = pw`, `c` and `z` ignored), challenge–response
(Section 18.6.1; two moves: `t` empty) and the protocols derived from Sigma protocols (Schnorr,
Section 19.1, Okamoto, GQ; three moves). The verifier keeps a state `vst` between its two steps (it
may store `t`, `c` and its coins there), and the prover a state `pst`. The **stateful** protocols of
Section 18.5 (one-time passwords, where `vk` and `sk` change after each run) are not covered, and
the attack games are the stateless ones: the book allows the interleaving of eavesdropping and
impersonation only for stateful protocols.

**Algorithms.**

| Algorithm | Inputs | Outputs | Randomized |
| --- | --- | --- | --- |
| `G` | — | `vk`, `sk` | yes |
| `P₁` | `sk` | `t`, `pst` | yes |
| `V₁` | `vk`, `t` | `c`, `vst` | yes |
| `P₂` | `sk`, `pst`, `c` | `z` | yes |
| `V₂` | `vk`, `vst`, `z` | `b` | no |

Each receives first the parameters `(1^λ)`. `V₂` outputs `accept` as the word `[true]`; any other
word is `reject`. `V₂` is deterministic without loss of generality, since `V₁` may pass its coins
in `vst`. Keys, messages and states are the implementation's words.

**Propositions.**

1. `Correct` (Definition 18.1): for every `(vk, sk)` that `G` may output, the interaction of
   `P(sk)` with `V(vk)` ends in `accept` with probability `1`.
2. `Secure atk` with `λ` bits, for an attack `atk` (one per definition): for every adversary
   `A : Machine k`, `2^λ · Pr[A wins] ≤ cost A`, where `k` is the number of channels the attack
   uses (below). The challenger runs `(vk, sk) ← G()` and gives `A` the parameters and `vk` (or
   the empty word when `vk` is secret). The challenger has six channels:
   * `0`, *transcript* (eavesdropping): an honest run of `P(sk)` with `V(vk)`, answered
     `encodeTuple [t, c, z]`;
   * `1`, *prover open* and `2`, *prover respond* (active probing): `1` starts an instance `i` of
     `P(sk)` and answers `(i, t)` (`i` in unary); `2` takes `(i, c)` and answers `z`, once per
     instance. Instances may be interleaved arbitrarily (concurrent probing);
   * `3`, *begin impersonation*: ends the probing phase; transcripts and prover instances are no
     longer available. Without this cut, an active adversary could relay a prover instance to the
     verifier, which the book's phases exclude;
   * `4`, *verifier open* and `5`, *verifier finish*: `4` takes `t`, starts an instance `j` of
     `V(vk)` and answers `(j, c)`; `5` takes `(j, z)` and answers `V`'s decision, once per
     instance. An instance opened after channel `3` is an impersonation attempt; before it, a
     verifier instance is available only in the weak active game (probing of the verifier).
   The adversary wins if an impersonation attempt ends in `accept`. The attacks:
   * direct (Def. 18.2): `vk` given, one attempt, no transcripts, no probing;
   * eavesdropping (Def. 18.6): as direct, with transcripts;
   * weak eavesdropping (Def. 18.7): `vk` secret, transcripts, any number of **sequential**
     attempts (an attempt may be opened only when no other is pending);
   * active (Def. 18.8): `vk` given, concurrent prover probing, one attempt;
   * weak active (Def. 18.9): `vk` secret, concurrent probing of provers and verifiers (whose
     decisions the adversary learns), any number of **concurrent** attempts.
   Malformed or disallowed queries are answered with the empty word and change nothing. The
   decision of every verifier instance is returned to the adversary (in the games with one attempt,
   it is the end of the game).
   An adversary has only the channels its attack can use (`Attack.channels`): `3, 4, 5` always,
   `0` with eavesdropping, `1, 2` with prover probing; its channel `i` is the challenger's channel
   `(Attack.channels atk)[i]`. The others are always answered with the empty word, so dropping
   them loses nothing, and the adversary's description length (a factor `3^k` in `descLen`) is not
   inflated by channels it cannot use: a direct-attack adversary is a `Machine 3`, an active one a
   `Machine 5`.

**Parameter conditions.** Security with `λ` bits is a concrete bound; a protocol with a short
secret (e.g. a password of fewer than `λ` bits, Section 18.3) cannot meet it at that `λ`, and the
instantiation chooses `λ` accordingly.

**Notes.** Weak eavesdropping security (Definition 18.7) is motivated in the book by the
stateful one-time-password protocols of Section 18.5, which this model excludes; the primitive is
well defined for stateless protocols but has no specific instance in the book.

**Cost.** The steps of one run each of the five algorithms at their worst case (one run of the
protocol runs each of `P₁`, `V₁`, `P₂`, `V₂` once; `G` runs once per key), plus the description
length of each machine.
-/

namespace Foundations

open SigabaNeo

namespace ID

/-- The parameters of an identification protocol. -/
structure Params where
  /-- `λ`: the bits of security. -/
  secBits : ℕ

/-- The algorithms: `G` (`0`), `P₁` (`1`), `V₁` (`2`), `P₂` (`3`), `V₂` (`4`). -/
abbrev Alg := Fin 5

/-- `G`, the algorithm `0`. -/
def Alg.gen : Alg := 0

/-- `P₁`, the algorithm `1`: the prover's first move. -/
def Alg.prove1 : Alg := 1

/-- `V₁`, the algorithm `2`: the verifier's challenge. -/
def Alg.verify1 : Alg := 2

/-- `P₂`, the algorithm `3`: the prover's response. -/
def Alg.prove2 : Alg := 3

/-- `V₂`, the algorithm `4`: the verifier's decision. -/
def Alg.verify2 : Alg := 4

/-- The signatures of the algorithms. -/
def sig (a : Alg) : AlgSig :=
  if a = Alg.gen then
    { name := "G", inputs := [], outputs := ["vk", "sk"], randomized := true }
  else if a = Alg.prove1 then
    { name := "P1", inputs := ["sk"], outputs := ["t", "pst"], randomized := true }
  else if a = Alg.verify1 then
    { name := "V1", inputs := ["vk", "t"], outputs := ["c", "vst"], randomized := true }
  else if a = Alg.prove2 then
    { name := "P2", inputs := ["sk", "pst", "c"], outputs := ["z"], randomized := true }
  else
    { name := "V2", inputs := ["vk", "vst", "z"], outputs := ["b"], randomized := false }

/-- The encoded parameters given to every algorithm: `(1^λ)`. -/
def paramsWord (p : Params) : List Bool := encodeTuple [unary p.secBits]

section Algorithms

variable (p : Params) (impl : Impl sig)

/-- `G()`: the law of `(vk, sk)`. -/
noncomputable def gen : PMF (List Bool × List Bool) :=
  out2 impl Alg.gen (paramsWord p) []

/-- `P₁(sk)`: the law of the commitment and the prover's state. -/
noncomputable def prove1 (sk : List Bool) : PMF (List Bool × List Bool) :=
  out2 impl Alg.prove1 (paramsWord p) [sk]

/-- `V₁(vk, t)`: the law of the challenge and the verifier's state. -/
noncomputable def verify1 (vk t : List Bool) : PMF (List Bool × List Bool) :=
  out2 impl Alg.verify1 (paramsWord p) [vk, t]

/-- `P₂(sk, pst, c)`: the law of the response. -/
noncomputable def prove2 (sk pst c : List Bool) : PMF (List Bool) :=
  out1 impl Alg.prove2 (paramsWord p) [sk, pst, c]

/-- `V₂(vk, vst, z)`: the law of the decision (a point mass: `V₂` is deterministic). -/
noncomputable def verify2 (vk vst z : List Bool) : PMF (List Bool) :=
  out1 impl Alg.verify2 (paramsWord p) [vk, vst, z]

/-- An honest run of `P(sk)` with `V(vk)`: the law of the transcript `(t, c, z)` and of the
decision. -/
noncomputable def honestRun (vk sk : List Bool) :
    PMF ((List Bool × List Bool × List Bool) × List Bool) :=
  (prove1 p impl sk).bind fun tp =>
    (verify1 p impl vk tp.1).bind fun cv =>
      (prove2 p impl sk tp.2 cv.1).bind fun z =>
        (verify2 p impl vk cv.2 z).map fun b => ((tp.1, cv.1, z), b)

end Algorithms

/-- Correctness (Definition 18.1): for every key pair `G` may output, the honest interaction
always ends in `accept`. -/
def Correct (p : Params) (impl : Impl sig) : Prop :=
  ∀ k ∈ (gen p impl).support, ∀ r ∈ (honestRun p impl k.1 k.2).support, r.2 = encBit true

/-! ### Attack games 18.1–18.3 -/

/-- An attack model: which of the features of Attack Games 18.1–18.3 and their weak variants are
available to the adversary. -/
structure Attack where
  /-- The adversary is given `vk`. -/
  givesVk : Bool
  /-- Honest transcripts can be requested (eavesdropping phase). -/
  eavesdrop : Bool
  /-- Prover instances can be probed (active probing phase). -/
  probeProver : Bool
  /-- Verifier instances can be probed before the impersonation phase. -/
  probeVerifier : Bool
  /-- More than one impersonation attempt is allowed. -/
  multiAttempts : Bool
  /-- Impersonation attempts may run concurrently. -/
  concurrentAttempts : Bool

/-- Attack Game 18.1 (direct attacks). -/
def Attack.direct : Attack := ⟨true, false, false, false, false, false⟩

/-- Attack Game 18.2 (eavesdropping attacks). -/
def Attack.eavesdropping : Attack := ⟨true, true, false, false, false, false⟩

/-- The weak version of Attack Game 18.2 (secret `vk`, sequential attempts). -/
def Attack.weakEavesdropping : Attack := ⟨false, true, false, false, true, false⟩

/-- Attack Game 18.3 (active attacks). -/
def Attack.active : Attack := ⟨true, false, true, false, false, false⟩

/-- The weak version of Attack Game 18.3 (secret `vk`, probing of verifiers, concurrent
attempts). -/
def Attack.weakActive : Attack := ⟨false, false, true, true, true, true⟩

/-- The challenger's channels an adversary of the attack `atk` has, in order: transcript (`0`)
with eavesdropping, prover open and respond (`1`, `2`) with prover probing, and always begin
impersonation, verifier open and verifier finish (`3`, `4`, `5`). -/
def Attack.channels (atk : Attack) : List (Fin 6) :=
  (if atk.eavesdrop then [0] else []) ++ (if atk.probeProver then [1, 2] else []) ++ [3, 4, 5]

/-- A direct-attack adversary has three channels. -/
theorem Attack.channels_direct_length : Attack.direct.channels.length = 3 := rfl

/-- An active-attack adversary has five channels. -/
theorem Attack.channels_active_length : Attack.active.channels.length = 5 := rfl

/-- The state of the challenger. -/
structure GameState where
  /-- The impersonation phase has begun. -/
  impersonating : Bool := false
  /-- The prover instances: the state `pst` of an instance awaiting its challenge, `none` once it
  has responded. -/
  provers : List (Option (List Bool)) := []
  /-- The verifier instances: the state `vst` and whether the instance is an impersonation
  attempt, `none` once it has decided. -/
  verifiers : List (Option (List Bool × Bool)) := []
  /-- The number of impersonation attempts opened. -/
  attempts : ℕ := 0
  /-- An impersonation attempt has ended in `accept`. -/
  won : Bool := false

/-- An impersonation attempt is pending. -/
def GameState.attemptPending (s : GameState) : Bool :=
  s.verifiers.any fun v => v.any fun e => e.2

/-- A verifier instance may be opened now. -/
def mayOpenVerifier (atk : Attack) (s : GameState) : Bool :=
  if s.impersonating then
    (atk.multiAttempts || s.attempts == 0) && (atk.concurrentAttempts || !s.attemptPending)
  else atk.probeVerifier

/-- The `i` an index word `iw` encodes in unary, if it does. -/
def decodeIndex (iw : List Bool) : Option ℕ :=
  if iw = unary iw.length then some iw.length else none

/-- The challenger of the attack game `atk`, with the keys `(vk, sk)`. -/
noncomputable def oracle (p : Params) (impl : Impl sig) (atk : Attack) (vk sk : List Bool) :
    Fin 6 × List Bool → StateT GameState PMF (List Bool) := fun q s =>
  let none' : PMF (List Bool × GameState) := PMF.pure ([], s)
  if q.1 = 0 then
    -- transcript
    if atk.eavesdrop && !s.impersonating then
      (honestRun p impl vk sk).map fun r => (encodeTuple [r.1.1, r.1.2.1, r.1.2.2], s)
    else none'
  else if q.1 = 1 then
    -- prover open
    if atk.probeProver && !s.impersonating then
      (prove1 p impl sk).map fun tp =>
        (encodeTuple [unary s.provers.length, tp.1],
          { s with provers := s.provers ++ [some tp.2] })
    else none'
  else if q.1 = 2 then
    -- prover respond
    if atk.probeProver && !s.impersonating then
      match decodeArgs 2 q.2 with
      | some [iw, c] =>
        match decodeIndex iw with
        | some i =>
          match s.provers.getD i none with
          | some pst =>
            (prove2 p impl sk pst c).map fun z => (z, { s with provers := s.provers.set i none })
          | none => none'
        | none => none'
      | _ => none'
    else none'
  else if q.1 = 3 then
    -- begin impersonation
    PMF.pure ([], { s with impersonating := true })
  else if q.1 = 4 then
    -- verifier open
    if mayOpenVerifier atk s then
      (verify1 p impl vk q.2).map fun cv =>
        (encodeTuple [unary s.verifiers.length, cv.1],
          { s with verifiers := s.verifiers ++ [some (cv.2, s.impersonating)],
                   attempts := if s.impersonating then s.attempts + 1 else s.attempts })
    else none'
  else
    -- verifier finish
    match decodeArgs 2 q.2 with
    | some [jw, z] =>
      match decodeIndex jw with
      | some j =>
        match s.verifiers.getD j none with
        | some (vst, isAttempt) =>
          -- only the decision (accept iff `V` output `[true]`) reaches the adversary (§18.6)
          (verify2 p impl vk vst z).map fun b =>
            (encBit (b == encBit true),
              { s with verifiers := s.verifiers.set j none,
                       won := s.won || (isAttempt && b == encBit true) })
        | none => none'
      | none => none'
    | _ => none'

/-- The attack game `atk`: `(vk, sk) ← G()`, then the adversary runs on the parameters and `vk`
(or the empty word if `vk` is secret) against the challenger; its channel `i` is the challenger's
channel `atk.channels[i]`. -/
noncomputable def exp (p : Params) (impl : Impl sig) (atk : Attack)
    (A : Machine atk.channels.length) : PMF (List Bool × GameState) :=
  (gen p impl).bind fun k =>
    A.runWith (fun q => oracle p impl atk k.1 k.2 (atk.channels.get q.1, q.2))
      (encodeTuple [paramsWord p, if atk.givesVk then k.1 else []]) {}

/-- Security against the attack `atk` with `λ` bits: every adversary has
`cost / Pr[A wins] ≥ 2^λ`. -/
def Secure (p : Params) (impl : Impl sig) (atk : Attack) : Prop :=
  ∀ A : Machine atk.channels.length,
    WinBits p.secBits A.cost (prob (exp p impl atk A) fun r => r.2.won = true)

/-- The cost: one run of each algorithm at its worst-case steps, plus the description length of
each machine. -/
def cost (impl : Impl sig) : ℕ :=
  ∑ a : Alg, ((impl.machine a).time + (impl.machine a).descLen)

/-- The primitive with correctness (`0`) and security against `atk` (`1`). -/
def primitive (atk : Attack) (p : Params) : Primitive where
  Params := Params
  params := p
  encodeParams := paramsWord
  Alg := Alg
  sig := sig
  PropIndex := Fin 2
  prop i p impl := if i = 0 then Correct p impl else Secure p impl atk
  cost _ impl := cost impl

end ID

/-- An identification protocol secure against direct attacks (Definition 18.2). -/
def IDDirect (p : ID.Params) : Primitive := ID.primitive ID.Attack.direct p

/-- An identification protocol secure against eavesdropping attacks (Definition 18.6). -/
def IDEavesdrop (p : ID.Params) : Primitive := ID.primitive ID.Attack.eavesdropping p

/-- An identification protocol weakly secure against eavesdropping attacks (Definition 18.7). -/
def IDWeakEavesdrop (p : ID.Params) : Primitive := ID.primitive ID.Attack.weakEavesdropping p

/-- An identification protocol secure against active attacks (Definition 18.8). -/
def IDActive (p : ID.Params) : Primitive := ID.primitive ID.Attack.active p

/-- An identification protocol weakly secure against active attacks (Definition 18.9). -/
def IDWeakActive (p : ID.Params) : Primitive := ID.primitive ID.Attack.weakActive p

end Foundations
