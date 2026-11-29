# Cryptanalysis notebook

Distilled from formalizing number-theoretic assumptions (DL, CDH, DDH, power-DL, RSA, factoring)
with security functions `H` = floor(log2 of the cheapest surveyed attack), and from reviewing which
claims were too strong.

## The cost model decides what an attack is
- Cost is machine steps plus the description length of the transition table. Precomputation is
  free and only the stored advice is charged, so preprocessing attacks are valid: generic DL with
  advice costs about `q^{1/3}` instead of `√q`; NFS with a precomputed factor base leaves only the
  descent; Coppersmith's factorization factory beats plain GNFS for RSA moduli. Check these first
  when a claimed strength follows the usual (precomputation-free) estimates.
- Any table that depends only on public parameters can be hard-wired. Keyless search problems at
  fixed parameters (collisions of a fixed hash, a double opening of a keyless commitment) are
  broken by a machine printing a precomputed answer: if the instance does not depend on fresh
  randomness, look for such a constant attacker.
- Gains: decision problems use the squared advantage, search problems the success probability.
  An attack refuting `HardAt k` needs `cost ≤ 2^c · gain` with `c < k` and positive gain.

## Look for degenerate parameters first
- Problems whose instance distribution is empty or trivial at some parameter (no valid RSA key
  pair for `(ℓ, e)`, `d = 0` powers, a group that is not of prime order, `p` not prime, an
  embedding degree ≤ 2) often still receive a positive `H`. A zero-cost solution or a vacuous
  claim there is an easy refutation or an important finding.
- Check validity predicates and certificates rather than trusting parameter names.

## Discrete logarithm family
- Generic: Pollard rho `√(πq/4)`, BSGS `2√q`, preprocessing `q^{1/3}`. Pohlig–Hellman if the
  group order is not prime.
- `Z_p^*`: GNFS `L_p[1/3, (64/9)^{1/3}]`, SNFS `(32/9)^{1/3}` for special `p` (near a power of two,
  sparse); NFS descent after precomputation. DDH in all of `Z_p^*` (not the order-`q` subgroup)
  falls to the Legendre symbol.
- Elliptic curves: MOV/Frey–Rück transfer to `F_{p^k}` when the embedding degree `k` is small
  (then exTNFS/SexTNFS there), Smart's attack when the curve is anomalous (`q = p`), the pairing
  test for DDH when a pairing exists.
- Power problems (`g^{α^i}`, static DH): Brown–Gallant–Cheon with `s | q ∓ 1`, `s ≤ d`, cost
  `√(q/s) + √s` (or `+ s`), and with precomputation `(q/s)^{1/3} + s^{1/3}`.

## Factoring / RSA
- GNFS `L_n[1/3, 1.923]`, factorization factory per-instance `L[1/3, ≈1.639]` after free
  precomputation, ECM `L_p[1/2, √2]` (irrelevant for balanced primes), QS `L_n[1/2, 1]`, rho.
- Key-generation flaws (shared or close primes, small `d` (Wiener), weak generators, huge `e`
  with `x^e = x`) only apply when the instance distribution allows them; read the generator.

## Method
- Write the attack as an explicit machine whose law on the encoded instance you can compute;
  exhaustive search plus a modular-exponentiation program is often enough for small parameters.
- Compute the bound as an exact or certified number (`Nat` / fixed point), and keep a margin
  for rounding. State the cost unit (group operations vs machine steps) and convert
  conservatively.
- An attack on a toy parameter does not lower the strength at real parameters; report the
  parameter it applies to.
