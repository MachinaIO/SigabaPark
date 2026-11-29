# Design notebook

Distilled from constructing and proving textbook primitives (ciphers, PRG/PRF reductions, MACs,
UHFs, secret sharing, key exchange, Sigma protocols, hashing, PKE) as explicit machines.

## Read the problem first
- Expand `prop i` of the primitive and check every proposition against the parameters before
  designing: a degenerate parameter (empty message space, length 0, `κ = 0`, `d = 0`) can make a
  proposition vacuous or false; note which case you are in.
- Exact-equality propositions (perfect secrecy, perfect privacy, equal simulator laws) are only
  reachable when every probability is dyadic. Clocked fair-coin machines produce multiples of
  `2^-time`, so uniform sampling of `Z_q` for odd `q` is impossible exactly. Use power-of-two
  structures (bit strings, `GF(2^k)`) for exact notions; over `Z_q` aim for statistical notions and
  pay `q / 2^t` per sampled element (`t` coins reduced mod `q` are dominated by `(1 + q/2^t)` times
  uniform, a multiplicative factor in reductions, not an additive one).
- Keys of symmetric primitives are sampled by the experiment; do not try to bias them.

## Structure the proof as a law interface plus machines
- Separate (a) a pure-function / law-level description of the scheme ("`E` has the law
  `(G k).map (xor m)`"), (b) the probabilistic core proved against that interface, and (c) the
  existence of machines satisfying the interface with a cost bound. State (c) as its own theorem
  node; the main `Spec` theorem is then a sketch importing it. This keeps the hard probability
  argument independent of tape engineering.
- Prove a deterministic algorithm's output law is a point mass once (by induction on the clock,
  using that transitions ignore the coin) and reuse it.
- A clocked machine reads only a prefix of its input: a law required "for every word" (e.g. every
  public key, every ciphertext) is unsatisfiable when unboundedly long inputs must be inspected.
  Require laws only on honest/bounded inputs, reject long inputs explicitly, or cap lengths
  (e.g. a tag length cap equal to the signer's clock).

## Machines
- Tape programs (`Prog`/`XProg`) compiled by `toMachine` give explicit law and cost lemmas;
  coin-free programs have point-mass semantics. Parse `encodeTuple` inputs frame by frame
  (`unfrP`), write outputs with `frP`; use a checked frame parser when malformed input must be
  rejected.
- Uniform length bounds double after each frame read and make clocks quadratic or worse; per-tape
  bounds (`timeBoundT`, framed sub-programs) keep costs linear in the relevant words.
- Description length is `6 · states · 3^tapes · …`: every extra tape multiplies the constant by 3.
  Minimise tapes; reuse a machine shape across algorithms.
- Calling a sub-implementation's machine: run it on the first frame and carry the rest
  (`onFirst`); `andThenLin` composition multiplies costs, so chains of `n` calls cost
  `factor^n · cost^n`. Prefer one loop around a single copy over unrolled chains when the number
  of calls depends on a parameter.
- Modular arithmetic on fixed-width little-endian words: keep registers one bit wider than the
  modulus (`2m ≤ 2^W`), reduce inputs first, and use Fermat inversion (`x^(p−2)`) instead of an
  extended Euclid program.

## Reductions
- Write the reduction as a law statement relating the adversary's experiment to the reduction's
  experiment, then bound cost separately as `cost B ≤ F · cost A`. Concrete bit loss: from
  `adv_A ≤ c · adv_B + δ` and `k` bits of the assumption, `λ` bits follow when
  `2^λ (c^2 F + …) ≤ 2^k`; squared advantages (decision games) halve bits when the target notion is
  linear (search games), and sums of `n` advantages cost `log n` bits.
- Never leave a reduction factor existential (`∃ F`): a large enough `F` makes the security clause
  vacuous. Make `F` an explicit function of the parameters and sub-machine costs.
- Hybrids with fixed challenge bits (two wrappers `B_0`, `B_1`) avoid a random-bit guess and keep
  laws exact.
- Reductions whose machine `B` must keep its own oracle channel need an inlining kit with a host
  that has channels (relay for forwarded queries, forwarding routines for local computation plus
  host queries). Inputs that the reduction computes at run time can be fetched through a dedicated
  channel before the adversary starts.
- Identical-until-bad and lazy resampling (swap the challenge into an unused coordinate) give the
  standard embedding arguments (one-time signatures, position guessing). Bias of a fair-coin
  position sampler enters as a factor `2^t / ⌊2^t / q⌋`.

## Cost and honesty
- Make `N` the exact `cost` of the implementation when possible (equality lemmas), otherwise a
  closed-form upper bound in the parameters.
- If a statement turns out false or unreachable with the available tools, add a corrected node
  (e.g. polynomial instead of cubic cost, a law only at honest keys) and say why; do not weaken
  silently.
- Before using an input in a game, check it is in the declared space; an accepted output outside
  the message space is a rejection.
