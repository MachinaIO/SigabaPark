import Definitions.Def_Foundations_Game
import SigabaNeoStd.Lattices.Estimator.Fx
import Cslib.Probability.PMF

/-!
# The RSA and factoring assumptions, with a security function

Boneh–Shoup, *A Graduate Course in Applied Cryptography* (v0.6): `RSAGen(ℓ, e)` (Section 10.3,
p. 403), the RSA attack game (Attack Game 10.3, p. 404) and the RSA assumption for `(ℓ, e)`
(Definition 10.5, p. 405); the analysis of factoring and RSA in Section 16.4 (p. 696–704).

**Parameters.** As in the book, `ℓ` is the bit length of *each* prime (not of the modulus) and
`e` is the encryption exponent, a fixed system parameter. The book asks `ℓ > 2` and `e > 2` odd.
The modulus `n = pq` has `2ℓ − 1` or `2ℓ` bits; "RSA-2048" is `ℓ = 1024`.

**Instances (`RSAGen`, p. 403).** `p` is a random `ℓ`-bit prime with `gcd(e, p − 1) = 1`, and `q`
a random `ℓ`-bit prime with `gcd(e, q − 1) = 1` and `q ≠ p`. "Random `ℓ`-bit prime" is read as
uniform on the primes in `[2^(ℓ−1), 2^ℓ)` (the procedure of Section 16.4.2.2, p. 700: draw
random `ℓ`-bit integers until one is prime). So `(p, q)` is uniform on the ordered pairs of
distinct elements of `goodPrimes ℓ e` (`modLaw`). The book's conditions give
`gcd(e, (p − 1)(q − 1)) = 1`. Then `x ←R Z_n` (uniform on `{0, …, n − 1}`) and `y = x^e mod n`.
When no such pair exists (for example `e` even, or `ℓ` tiny) the law is a point mass on an
instance with no solution, so the assumption claims nothing there.

**Words.** A number `v` given in `W` bits is `natWord W v` (low bit first, exactly `W` bits).
Following Attack Game 10.3 ("the challenger and the adversary take `(ℓ, e)` as input"), every
instance starts with `1^ℓ` and `e` (in `Nat.size e` bits); `n`, `y` and `x` take `2ℓ` bits, the
factors `ℓ` bits.

**Problems.**

* `RSA` (Attack Game 10.3, Definition 10.5): given `(1^ℓ, e, n, y)`, output `x`. The solution set
  is `{natWord (2ℓ) x}`: since `x ↦ x^e` permutes `Z_n` (Theorem 10.1), `x` is the only solution,
  and the book's advantage is `Pr[x̂ = x]`.
* `Factoring`: given `(1^ℓ, e, n)` with `n` from `RSAGen(ℓ, e)`, output `p` or `q` (`ℓ` bits). The
  book has no separate attack game for factoring; it states the assumption in words ("it is
  widely believed that factoring `n` is hard", p. 404; "step 1: factor `n` to obtain `p` and `q`",
  Section 16.4, p. 696). We take the moduli of `RSAGen(ℓ, e)`, so the two problems share their
  laws on `n`, and RSA reduces to Factoring (Section 16.4, steps 1–3, p. 696).

The t-repeated RSA game (Attack Game 13.4, p. 540) has a reveal oracle and is equivalent to RSA
(Lemma 13.6), so it is not a separate assumption here.

## The security function `H`

`H (ℓ, e)` is the `log₂` of the cheapest known classical attack, rounded down (`H`). The book says
the best known way to invert RSA is to factor `n` (Section 16.4, p. 696), so both assumptions get
the same `H`. Each attack is a separate definition, in bits (`log₂` of its cost):

| Attack | Cost | Source |
| --- | --- | --- |
| `gnfsBits` | `L_n[1/3, (64/9)^{1/3}] / e^{4.69}` | GNFS, Boneh–Shoup (16.10) p. 697; calibration of NIST FIPS 140-3 IG D.B |
| `factoryBits` | `L_n[1/3, 1.638] / e^{4.69}` | Coppersmith's factorization factory (1993), precomputation free |
| `qsBits` | `L_n[1/2, 1]` | quadratic sieve (Pomerance 1982/1985) |
| `ecmBits` | `L_p[1/2, √2]` | ECM (Lenstra 1987), Boneh–Shoup p. 697; also Pollard `p − 1` |
| `rhoBits` | `√p` | Pollard rho (1975); dominates trial division |
| `guessBits` | `n` | guessing `x` (gain `1/n`) |

with `L_x[a, c] = exp(c (ln x)^a (ln ln x)^{1−a})`, every `o(1)` taken as `0`.

**Cost unit and the gap.** The framework counts machine steps plus description length
(`Machine.cost`). The estimates count "operations" (arithmetic on numbers of `O(log n)` bits, or
the NIST calibration's unit). A Turing machine needs at least one step per operation, and in fact
`poly(log n)` steps, so counting operations *understates* the machine cost: the claim errs on the
low side. The heuristic `o(1) = 0` does not; the NIST offset `e^{4.69}` (which brings the GNFS
formula to NIST's figures: 80 bits at 1024, 112 at 2048, 128 at 3072, 192 at 7680, 256 at 15360 —
SP 800-57 Part 1 Rev. 5, Table 2) is applied to both NFS variants for that reason.

**Why the factory is included.** `Machine.cost` charges the description length of the attacker
but not the work that produced it. Coppersmith's factory precomputes, for all moduli of a given
size, a table of `L^{1.639}` sieved pairs (at a cost `L^{2.006}`, not charged); each modulus is
then factored in time `L^{1.639}` (Coppersmith, "Modifications to the number field sieve",
J. Cryptology 6, 1993; constants as in Al Aswad–Thomé–Pierrot, "Discrete logarithm factory",
IACR CiC 1(3), 2024, Table 3: precomputation `2.01`, per instance `1.64`; Bernstein–Lange, "Batch
NFS", SAC 2014). The table lives in the attacker's states, costing about its size, so the cost is
about `L^{1.638}` per instance. This is what makes `H` lower than the NIST figures: about 92
instead of 112 bits at RSA-2048 (`estimate_rsa2048`; `H = estimate` once a key exists, `H_eq_estimate`; the GNFS alone gives 110, `gnfs_rsa2048`). Under an area–time metric the factory does not help
(Bernstein–Lange: `L^{1.976}`), but this framework's metric is time plus description length.

**Attacks the book lists that do not apply.** Shared or dependent primes, non-uniform primes
(ROCA), fault injection and a small secret exponent (Wiener, Theorem 16.5) (Section 16.4.2–16.4.4,
p. 698–704) all exploit a key generation or an implementation other than `RSAGen(ℓ, e)`, whose
primes are uniform and independent and whose `d = e^{−1} mod φ(n)` is about `n`-sized. Coppersmith's
small-root attacks on small `e` need a small or stereotyped `x`; here `x` is uniform in `Z_n`.

**Guard.** `H = 0` unless `ℓ > 2`, `e` is odd and `2 < e < 2^256`. The upper bound is the one of
FIPS 186-4 (Appendix B.3.1) and FIPS 186-5. A huge `e` can make RSA trivial: for `e = 1 + M` with `M` a common multiple of
all `p − 1` (`p` an `ℓ`-bit prime), `x^e = x` for every key. `H = 0` also when `RSAGen(ℓ, e)` has
no key (no two distinct good primes; e.g. `ℓ = 3, e = 3`, `H_noKey`), where both problems would
have empty solution sets; otherwise `H` is the computable `estimate` (`H_eq_estimate`).

**Numerics.** The estimates are evaluated in the Lattice Estimator's 48-bit fixed-point arithmetic
(`SigabaNeo.Lattices.Estimator.Fx`), with `ln n` and `ln p` replaced by their lower bounds
`(2ℓ − 2) ln 2` and `(ℓ − 1) ln 2` (`n ≥ 2^(2ℓ−2)`, `p ≥ 2^(ℓ−1)`; the costs increase with `n`
and `p`). The constants are rounded down: `(64/9)^{1/3} = 1.92299… ↦ 1.9229`, the factory's
`≈ 1.639 ↦ 1.638`. The fixed-point error (about `2^{−40}` relative) is absorbed by subtracting
`2^{−10}` bits before the floor (`margin`). These are computed approximations, not proven
bounds on the real formulas.
-/

namespace Foundations

open SigabaNeo
open SigabaNeo.Lattices.Estimator (Fx)

namespace RSA

/-! ### Parameters, instances and words -/

/-- The parameters of the RSA assumption for `(ℓ, e)` (Definition 10.5). -/
structure Params where
  /-- `ℓ`: the bit length of each prime `p`, `q`. -/
  primeBits : ℕ
  /-- `e`: the encryption exponent. -/
  e : ℕ

/-- The `ℓ`-bit primes `p` with `gcd(e, p − 1) = 1`: those `RSAGen(ℓ, e)` may choose. -/
def goodPrimes (ℓ e : ℕ) : Finset ℕ :=
  (Finset.Ico (2 ^ (ℓ - 1)) (2 ^ ℓ)).filter fun p => p.Prime ∧ Nat.Coprime e (p - 1)

/-- The ordered pairs `(p, q)` of distinct good primes. -/
def primePairs (ℓ e : ℕ) : Finset (ℕ × ℕ) :=
  (goodPrimes ℓ e ×ˢ goodPrimes ℓ e).filter fun pq => pq.1 ≠ pq.2

/-- The uniform law on `{0, …, n − 1}` (on `{0}` if `n = 0`): `x ←R Z_n`. -/
noncomputable def uniformBelow (n : ℕ) : PMF ℕ :=
  Cslib.Probability.PMF.uniformOfFinset (Finset.range (max n 1)) (Finset.nonempty_range_iff.mpr (by omega))

/-- The law of `(p, q)` in `RSAGen(ℓ, e)`, if there is a pair: `p` uniform among the good primes,
`q` uniform among the others. -/
noncomputable def modLaw (p : Params) (h : (primePairs p.primeBits p.e).Nonempty) :
    PMF (ℕ × ℕ) :=
  Cslib.Probability.PMF.uniformOfFinset _ h

/-- `v` in exactly `W` bits, low bit first. -/
def natWord (W v : ℕ) : List Bool := (List.range W).map v.testBit

/-- The parameters as given to the adversary: `1^ℓ` and `e`. -/
def paramsWords (p : Params) : List (List Bool) :=
  [unary p.primeBits, natWord p.e.size p.e]

/-- The RSA instance `(n, y)` with its parameters. -/
def rsaWord (p : Params) (n y : ℕ) : List Bool :=
  encodeTuple (paramsWords p ++ [natWord (2 * p.primeBits) n, natWord (2 * p.primeBits) y])

/-- The factoring instance `n` with its parameters. -/
def factWord (p : Params) (n : ℕ) : List Bool :=
  encodeTuple (paramsWords p ++ [natWord (2 * p.primeBits) n])

/-- The law of RSA instances with their solution sets (Attack Game 10.3): `(n, d) ← RSAGen(ℓ, e)`,
`x ←R Z_n`, `y ← x^e`; the adversary gets `(n, y)` and must output `x`. -/
noncomputable def rsaInstances (p : Params) : PMF (List Bool × Set (List Bool)) :=
  if h : (primePairs p.primeBits p.e).Nonempty then
    (modLaw p h).bind fun pq =>
      (uniformBelow (pq.1 * pq.2)).map fun x =>
        (rsaWord p (pq.1 * pq.2) (x ^ p.e % (pq.1 * pq.2)), {natWord (2 * p.primeBits) x})
  else PMF.pure ([], ∅)

/-- The law of factoring instances with their solution sets: `n` from `RSAGen(ℓ, e)`; the
adversary must output `p` or `q`. -/
noncomputable def factInstances (p : Params) : PMF (List Bool × Set (List Bool)) :=
  if h : (primePairs p.primeBits p.e).Nonempty then
    (modLaw p h).map fun pq =>
      (factWord p (pq.1 * pq.2), {natWord p.primeBits pq.1, natWord p.primeBits pq.2})
  else PMF.pure ([], ∅)

/-! ### The attacks, in bits (fixed point) -/

/-- `ln n` for the smallest modulus, `n = 2^(2ℓ−2)`. -/
def lnN (ℓ : ℕ) : Fx := ((2 * ℓ - 2 : ℕ) : ℤ) * Fx.LN2

/-- `ln p` for the smallest prime, `p = 2^(ℓ−1)`. -/
def lnP (ℓ : ℕ) : Fx := ((ℓ - 1 : ℕ) : ℤ) * Fx.LN2

/-- `log₂ L_x[1/3, c] = c · (ln x)^{1/3} (ln ln x)^{2/3} / ln 2`, from `ln x`. -/
def lThirdBits (c lnx : Fx) : Fx :=
  Fx.div (Fx.mul c (Fx.mul (Fx.pow lnx (Fx.ofRat 1 3)) (Fx.pow (Fx.ln lnx) (Fx.ofRat 2 3))))
    Fx.LN2

/-- `log₂ L_x[1/2, c] = c · (ln x · ln ln x)^{1/2} / ln 2`, from `ln x`. -/
def lHalfBits (c lnx : Fx) : Fx :=
  Fx.div (Fx.mul c (Fx.sqrt (Fx.mul lnx (Fx.ln lnx)))) Fx.LN2

/-- NIST's calibration offset of the NFS formula, `4.69` (natural log), in bits: `4.69 / ln 2`.
NIST FIPS 140-3 Implementation Guidance D.B (formerly FIPS 140-2 IG 7.5): the strength of an
`n`-bit modulus is `(1.923 · ∛(n ln 2) · ∛((ln(n ln 2))²) − 4.69) / ln 2`. -/
def nistOffsetBits : Fx := Fx.div (Fx.ofRat 469 100) Fx.LN2

/-- **General number field sieve** (Boneh–Shoup (16.10), p. 697, "the current fastest algorithm
for factoring RSA integers"; Buhler–Lenstra–Pomerance 1993), conjectured time
`L_n[1/3, (64/9)^{1/3}]`, with NIST's offset (FIPS 140-3 IG D.B). Agrees with SP 800-57's 80 /
112 / 128 / 192 / 256 bits at 1024 / 2048 / 3072 / 7680 / 15360-bit moduli. -/
def gnfsBits (ℓ : ℕ) : Fx := lThirdBits (Fx.ofRat 19229 10000) (lnN ℓ) - nistOffsetBits

/-- **Coppersmith's factorization factory** (D. Coppersmith, "Modifications to the number field
sieve", J. Cryptology 6(3), 1993): after a precomputation of `L_n[1/3, 2.006]` that depends only on
the size of `n`, each `n` is factored in time `L_n[1/3, 1.639]` with a stored table of about that
size (Bernstein–Lange, "Batch NFS", SAC 2014; Al Aswad–Thomé–Pierrot, IACR CiC 1(3), 2024,
Table 3). `Machine.cost` charges the table (description length) but not the precomputation. The
constant is rounded down to `1.638`, and NIST's NFS offset is applied as for `gnfsBits`. -/
def factoryBits (ℓ : ℕ) : Fx := lThirdBits (Fx.ofRat 1638 1000) (lnN ℓ) - nistOffsetBits

/-- **Quadratic sieve** (C. Pomerance, "The quadratic sieve factoring algorithm", Eurocrypt '84,
LNCS 209, 1985): heuristic time `L_n[1/2, 1]`. Beaten by the GNFS above about 100 decimal
digits. -/
def qsBits (ℓ : ℕ) : Fx := lHalfBits Fx.ONE (lnN ℓ)

/-- **Elliptic curve method** (H. W. Lenstra Jr., "Factoring integers with elliptic curves",
Annals of Math. 126, 1987; Boneh–Shoup p. 697): finds a prime factor `p` in conjectured time
`L_p[1/2, √2]` (times the cost `M(n)` of a multiplication mod `n`, dropped here). For balanced
primes `p ≈ √n` it is far slower than the GNFS (Boneh–Shoup p. 697). Pollard's `p − 1` method
(Proc. Cambridge Philos. Soc. 76, 1974) succeeds with bound `B` when `p − 1` is `B`-smooth, which
for a random prime has probability about `u^{−u}`, `u = ln p / ln B`; its cost-to-success ratio,
optimized over `B`, is the same `L_p[1/2, √2]`, so it is covered here. -/
def ecmBits (ℓ : ℕ) : Fx := lHalfBits (Fx.sqrt (Fx.ofInt 2)) (lnP ℓ)

/-- **Pollard rho** (J. M. Pollard, "A Monte Carlo method for factorization", BIT 15, 1975):
about `√p ≥ 2^((ℓ−1)/2)` steps to find `p`. Trial division (about `p / ln p` divisions) is
slower for every `ℓ`, so it is not listed separately. -/
def rhoBits (ℓ : ℕ) : Fx := Fx.ofRat ((ℓ - 1 : ℕ) : ℤ) 2

/-- **Guessing**: output a uniform `x̂ ∈ Z_n`; gain `1/n ≤ 2^{−(2ℓ−2)}`. Also any brute-force
inversion trying all `x`. -/
def guessBits (ℓ : ℕ) : Fx := Fx.ofInt ((2 * ℓ - 2 : ℕ) : ℤ)

/-- The fixed-point safety margin subtracted before the floor: `2^{−10}` bits. -/
def margin : Fx := Fx.ofRat 1 1024

/-- The cheapest attack, in bits (fixed point). -/
def cheapestBits (ℓ : ℕ) : Fx :=
  min (min (min (gnfsBits ℓ) (factoryBits ℓ)) (min (qsBits ℓ) (ecmBits ℓ)))
    (min (rhoBits ℓ) (guessBits ℓ))

/-- The parameters `H` makes a claim at: `ℓ > 2`, `e` odd, `2 < e < 2^256` (Attack Game 10.3;
FIPS 186-4 Appendix B.3.1). -/
def Admissible (p : Params) : Prop :=
  2 < p.primeBits ∧ p.e % 2 = 1 ∧ 2 < p.e ∧ p.e < 2 ^ 256

instance (p : Params) : Decidable (Admissible p) := by
  unfold Admissible; infer_instance

/-- The computable estimate: the floor of the `log₂` cost of the cheapest attack, `0` outside the
admissible parameters. -/
def estimate (p : Params) : ℕ :=
  if Admissible p then (Fx.floor (cheapestBits p.primeBits - margin)).toNat else 0

open Classical in
/-- The security function: the estimate, but `0` when `RSAGen(ℓ, e)` has no key to choose (no two
distinct `ℓ`-bit primes `p` with `gcd(e, p − 1) = 1`), where both problems would have an empty
solution set and any strength would hold vacuously. A premise `k ≤ H p` is proved from
`H_eq_estimate` and one witness pair. -/
noncomputable def H (p : Params) : ℕ :=
  if (primePairs p.primeBits p.e).Nonempty then estimate p else 0

theorem H_eq_estimate {p : Params} (h : (primePairs p.primeBits p.e).Nonempty) :
    H p = estimate p := by
  simp [H, h]

theorem H_le_estimate (p : Params) : H p ≤ estimate p := by
  unfold H; split_ifs <;> simp

end RSA

/-- **The RSA assumption for `(ℓ, e)`** (Attack Game 10.3, Definition 10.5): given `(n, y)` with
`(n, d) ← RSAGen(ℓ, e)`, `x ←R Z_n`, `y = x^e`, output `x`; `H p` bits. -/
noncomputable def RSAAssumption : Assumption where
  Params := RSA.Params
  problem p := Problem.search (RSA.rsaInstances p)
  H := RSA.H

/-- **The factoring assumption for RSA moduli**: given `n` from `RSAGen(ℓ, e)`, output a prime
factor; `H p` bits (Section 10.3, p. 404; Section 16.4). -/
noncomputable def FactoringAssumption : Assumption where
  Params := RSA.Params
  problem p := Problem.search (RSA.factInstances p)
  H := RSA.H

#check (RSAAssumption : Assumption)
#check (FactoringAssumption : Assumption)

namespace RSA

/-- No claim below the book's range: `H = 0` for `ℓ ≤ 2`. -/
theorem H_small (e : ℕ) : H ⟨2, e⟩ = 0 :=
  Nat.le_zero.mp ((H_le_estimate _).trans (by simp [estimate, Admissible]))

/-- No claim for an even exponent. -/
theorem H_even (ℓ : ℕ) : H ⟨ℓ, 4⟩ = 0 :=
  Nat.le_zero.mp ((H_le_estimate _).trans (by simp [estimate, Admissible]))

/-- The GNFS alone reproduces NIST's calibration at a 2048-bit modulus (SP 800-57: 112 bits;
the IG D.B formula gives 110.06 at the nominal size, here at `n ≥ 2^2046`). -/
theorem gnfs_rsa2048 : Fx.floor (gnfsBits 1024 - margin) = 110 := by decide +kernel

/-- RSA-2048 with `e = 65537`: `92` bits, set by the factorization factory. -/
theorem estimate_rsa2048 : estimate ⟨1024, 65537⟩ = 92 := by decide +kernel

/-- RSA-3072 with `e = 65537`: `111` bits (NIST: 128 without the factory). -/
theorem estimate_rsa3072 : estimate ⟨1536, 65537⟩ = 111 := by decide +kernel

/-- A toy size, a 64-bit modulus (`ℓ = 32`): `13` bits. -/
theorem estimate_toy : estimate ⟨32, 3⟩ = 13 := by decide +kernel

/-- At `ℓ = 5`, `e = 3` the key generation has something to choose from (`17` and `23` are
`5`-bit primes with `gcd(3, p − 1) = 1`), so the instance laws are not the empty fallback. -/
theorem primePairs_nonempty_toy : (primePairs 5 3).Nonempty :=
  ⟨(17, 23), by decide +kernel⟩

/-- A parameter with no key: `ℓ = 3`, `e = 3` (the 3-bit primes are 5 and 7, and `3 ∣ 7 − 1`), so
only `5` is good and no pair exists; `H = 0` there although `ℓ > 2` and `e` is admissible. -/
theorem H_noKey : H ⟨3, 3⟩ = 0 := by
  have : ¬ (primePairs 3 3).Nonempty := by
    rw [Finset.not_nonempty_iff_eq_empty]; decide +kernel
  simp [H, this]

end RSA

end Foundations
