import Definitions.Def_Foundations_DLog_Group
import SigabaNeoStd.Lattices.Estimator.Fx

/-!
# Security functions of the discrete-log assumptions: the known classical attacks

Each attack is an `AttackModel`: a name and the `log₂` of its cost (fixed point, the `Fx` of the
lattice estimator, `SigabaNeoStd.Lattices.Estimator.Fx`), `none` when it does not apply. The
security function of an assumption is `⌊min over its attacks⌋` (clipped at `0`) on parameters
that pass the validity check, and `0` elsewhere. Sources are Boneh–Shoup v0.6, Chapter 16
(printed pages 682–696) and Chapter 15 (p. 620), plus the papers named in each docstring.

## Units, and why the claim is conservative

The cost of an attacker in this framework is Turing-machine steps plus the description length
of its transition table (`docs/ASSUMPTIONS.md`). The attack costs below are counted in

* **group operations** for the generic attacks (rho, BSGS, preprocessing, Cheon): a Turing
  machine needs at least one step per group operation (in fact at least `log p` steps, to read
  an operand), and the advice of a preprocessing attack is at least one bit per stored element
  of the description, so the true cost of these attacks in steps is *at least* the number used;
* **the L-formula of the number field sieve with `o(1) = 0`, minus `nfsSlack = 10` bits** for
  the index-calculus attacks. The slack calibrates the formula to the record of Boudot, Gaudry,
  Guillevic, Heninger, Thomé and Zimmermann (CRYPTO 2020; Boneh–Shoup §16.2.1, p. 692): a 795-bit
  `Z_p^*` discrete log took about 3100 core-years ≈ `2^67.5` CPU cycles, while the formula gives
  `2^77.7`; a CPU cycle does at least the work of a Turing-machine step.

Polylogarithmic factors (the `Õ`) and the cost of the reductions (MOV pairing, Pohlig–Hellman
bookkeeping) are dropped, which also only lowers the claim. A claim lower than the true strength
is safe; the claims are nonetheless *heuristic*: no attack below is proved optimal, and the
NFS costs rest on the usual smoothness heuristics. `H` is a claimed strength, which the
harness lowers when Cryptanalysis proves a cheaper attack (`Assumption.Attack`).

## Free precomputation

Parameters are fixed, so an attacker may depend on them, and only the *size* of its table is
charged (as description length), not the work to compute it. Two known attacks exploit exactly
this and are included:

* `preprocessing` (Boneh–Shoup Remark 16.3, p. 696 and Exercise 18.19; Bernstein–Lange,
  *Non-uniform cracks in the concrete*, ASIACRYPT 2013; Corrigan-Gibbs–Kogan, EUROCRYPT 2018):
  advice of `q^{1/3}` group elements and `q^{1/3}` online group operations find discrete logs in
  any group of order `q`. This lowers every generic claim from `≈ log₂ q / 2` to `≈ log₂ q / 3`
  bits.
* `nfsPrecomp` (Boneh–Shoup §16.2.2, p. 692; the "descent" of Adrian et al., *Imperfect
  Forward Secrecy* (Logjam), CCS 2015, §3, after Barbulescu's thesis 2013): once the factor-base
  logarithms of `p` are known (advice of size `L_p[1/3, 0.961]`), an individual logarithm costs
  `L_p[1/3, 1.232]`.

Dropping these two would raise the claims to the usual "uniform" figures; the module keeps them
because the cost model of the framework admits them.
-/

namespace Foundations
namespace DLog
namespace Estimate

open SigabaNeo.Lattices.Estimator

/-! ### Attack models and the floor of the minimum -/

/-- A named attack: the `log₂` of its cost (fixed point), `none` when it does not apply. -/
structure AttackModel (α : Type) where
  /-- The attack's name. -/
  name : String
  /-- `log₂` of its cost, or `none`. -/
  bits : α → Option Fx

/-- The minimum of two optional costs (`none` = not applicable). -/
def optMin : Option Fx → Option Fx → Option Fx
  | none, b => b
  | a, none => a
  | some a, some b => some (min a b)

/-- The cheapest applicable attack of a list. -/
def minBits {α : Type} (as : List (AttackModel α)) (x : α) : Option Fx :=
  as.foldr (fun a acc => optMin (a.bits x) acc) none

/-- The claimed bits: the floor of the minimum, clipped at `0` (`0` if nothing applies). -/
def toBits : Option Fx → ℕ
  | none => 0
  | some x => (max 0 (Fx.floor x)).toNat

/-! ### Constants -/

/-- `log₂ n`, fixed point. -/
def lg (n : ℕ) : Fx := Fx.log2Nat n

/-- `(64/9)^{1/3} ≈ 1.92300`: the general number field sieve. -/
def cNFS : Fx := Fx.ofRat 19229994270 10000000000

/-- `(48/9)^{1/3} ≈ 1.74716`: exTNFS in `F_{p^k}`, `k ≥ 2` (Kim–Barbulescu, CRYPTO 2016). -/
def cTNFS : Fx := Fx.ofRat 17471609295 10000000000

/-- `(32/9)^{1/3} ≈ 1.52629`: the special number field sieve, and SexTNFS (Kim–Barbulescu
2016) for `F_{p^k}` with `p` of special form. -/
def cSNFS : Fx := Fx.ofRat 15262856567 10000000000

/-- `1.232`: the descent (individual logarithm) of the NFS once the factor base of the field
is precomputed (Adrian et al., CCS 2015, §3). -/
def cDescent : Fx := Fx.ofRat 1232 1000

/-- The calibration subtracted from every L-formula, in bits (see the module docstring). -/
def nfsSlack : Fx := Fx.ofInt 10

/-- `log₂ L_Q[1/3, c] = c · (ln Q)^{1/3} (ln ln Q)^{2/3} · log₂ e` (with `o(1) = 0`) minus the
slack, from `log₂ Q`. Fields with `ln Q ≤ 2` give `0`. -/
def lBits (c log2Q : Fx) : Fx :=
  let lnQ := Fx.mul log2Q Fx.LN2
  if lnQ ≤ 2 * Fx.ONE then 0
  else
    let lnln := Fx.ln lnQ
    Fx.mul (Fx.mul c (Fx.mul (Fx.pow lnQ (Fx.ofRat 1 3)) (Fx.pow lnln (Fx.ofRat 2 3))))
      Fx.LOG2E - nfsSlack

/-! ### Generic attacks (any group of prime order `q`) -/

/-- **Pollard rho** (Pollard 1978; with distinguished points, van Oorschot–Wiener, J. Cryptology
1999; Boneh–Shoup §16.1.1, p. 684): about `√(πq/4)` group operations. (`√(πq/4)` is the expected
count with the negation map on elliptic curves; without it, `√(πq/2)`; the smaller figure is
used for both families.) -/
def rho (q : ℕ) : Option Fx := some (Fx.idiv (lg q + Fx.log2 (Fx.div Fx.PI (Fx.ofInt 4))) 2)

/-- **Baby-step giant-step** (Shanks; Boneh–Shoup §16.1.1, p. 683): `2√q` group operations and
`√q` memory. Never cheaper than rho; listed for completeness. -/
def bsgs (q : ℕ) : Option Fx := some (Fx.ONE + Fx.idiv (lg q) 2)

/-- **Generic discrete log with preprocessing** (Boneh–Shoup Remark 16.3, p. 696; Bernstein–Lange
2013; Corrigan-Gibbs–Kogan 2018): advice of `q^{1/3}` elements and `q^{1/3}` group operations
online (constants dropped). -/
def preprocessing (q : ℕ) : Option Fx := some (Fx.idiv (lg q) 3)

/-! ### Index calculus in a finite field of size `Q` (given as `log₂ Q`) -/

/-- **General number field sieve** for discrete logs in `F_Q^*` (Gordon 1993, Schirokauer 1993;
Boneh–Shoup (16.5), p. 691): `L_Q[1/3, (64/9)^{1/3}]`. -/
def nfs (log2Q : Fx) : Option Fx := some (lBits cNFS log2Q)

/-- **NFS with precomputation** (descent only; Boneh–Shoup §16.2.2, p. 692; Adrian et al. 2015):
`L_Q[1/3, 1.232]`. Applied to prime fields and, conservatively, to extension fields. -/
def nfsPrecomp (log2Q : Fx) : Option Fx := some (lBits cDescent log2Q)

/-- **Special NFS** (Lenstra–Lenstra–Manasse–Pollard 1993 for factoring; for discrete logs
Gordon 1993 and Joux–Pierrot, PAIRING 2013; Boneh–Shoup §16.2 discusses only the GNFS):
`L_Q[1/3, (32/9)^{1/3}]` when the characteristic has a sparse/low-degree representation. -/
def snfs (log2Q : Fx) : Option Fx := some (lBits cSNFS log2Q)

/-- **exTNFS** in `F_{p^k}`, `k ≥ 2` (Kim–Barbulescu, CRYPTO 2016): `L_Q[1/3, (48/9)^{1/3}]`. -/
def tnfs (log2Q : Fx) : Option Fx := some (lBits cTNFS log2Q)

/-! ### Detecting a special prime -/

/-- The number of `1` bits of `n`. -/
def popcount (n : ℕ) : ℕ := (bitsLE (Nat.log2 n + 1) n).count true

/-- A heuristic detector of primes for which SNFS applies: `p` within `2^{⌊k/2⌋}` of `2^k` or
`2^{k+1}` (`k = ⌊log₂ p⌋`; Mersenne, pseudo-Mersenne, `2^k ± c`), or `p` of Hamming weight at
most `8` (sparse, Solinas-like). Other special forms (e.g. values of a low-degree polynomial at
a public integer, as for pairing-friendly families) are not detected. -/
def isSpecial (p : ℕ) : Bool :=
  let k := Nat.log2 p
  decide (p - 2 ^ k ≤ 2 ^ (k / 2)) || decide (2 ^ (k + 1) - p ≤ 2 ^ (k / 2)) ||
    decide (popcount p ≤ 8)

/-! ### `Z_p^*`: the attacks and the security function -/

/-- The attacks on discrete log in the order-`q` subgroup of `Z_p^*`. Pohlig–Hellman (§16.1.2,
p. 685) does not apply because the validity check requires `q` prime; the parity/Legendre attack
on DDH (§16.1.3, p. 687) needs an even group order, i.e. `q = 2`, where rho costs `< 2`. -/
def zpAttacks : List (AttackModel ZpParams) :=
  [ ⟨"rho", fun P => rho P.q⟩,
    ⟨"bsgs", fun P => bsgs P.q⟩,
    ⟨"preprocessing", fun P => preprocessing P.q⟩,
    ⟨"nfs", fun P => nfs (lg P.p)⟩,
    ⟨"nfs-precomputation", fun P => nfsPrecomp (lg P.p)⟩,
    ⟨"snfs", fun P => if isSpecial P.p then snfs (lg P.p) else none⟩ ]

/-- **The security function of DL, CDH and DDH in `Z_p^*`**: the floor of the cheapest attack of
`zpAttacks` on checked parameters, `0` otherwise. CDH and DDH get the DL figure: their best
known attacks solve DL (Boneh–Shoup §16.1.5, p. 690). -/
def zpH (P : ZpParams) : ℕ := if P.check then toBits (minBits zpAttacks P) else 0

/-! ### Elliptic curves: the attacks and the security function -/

/-- The multiplicative order of `x` mod `q` from the prime factors `fs` of `q − 1` (with
multiplicity): start at `q − 1` and remove each factor while `x^{k/f} ≡ 1`. -/
def multOrder (x q : ℕ) (fs : List ℕ) : ℕ :=
  fs.foldl (fun k f => if k % f = 0 ∧ powMod x (k / f) q = 1 then k / f else k) (q - 1)

/-- The embedding degree of the curve with respect to `q`: the order of `p` mod `q`
(`q ∣ p^k − 1`), computed from the factorization of `q − 1` in the certificate; `none` when
`q ∣ p` (the anomalous case). -/
def embeddingDegree (P : ECParams) : Option ℕ :=
  if P.p % P.q = 0 then none else some (multOrder P.p P.q (factorsPred P.cert P.q))

/-- `log₂ (p^k)` for the embedding degree `k`. -/
def movField (P : ECParams) : Option Fx :=
  (embeddingDegree P).map fun k => (k : ℤ) * lg P.p

/-- `MOV`/Frey–Rück transfer followed by a finite-field attack (Menezes–Okamoto–Vanstone 1993,
Frey–Rück 1994; Boneh–Shoup p. 620): the discrete log moves to `F_{p^k}^*`, `k` the embedding
degree. -/
def mov (atk : Fx → Option Fx) (P : ECParams) : Option Fx := (movField P).bind atk

/-- The same, only for `k ≥ 2` (the tower-NFS variants). -/
def movExt (atk : Fx → Option Fx) (P : ECParams) : Option Fx :=
  match embeddingDegree P with
  | some k => if 2 ≤ k then mov atk P else none
  | none => none

/-- **Smart's attack** on anomalous curves (Smart, J. Cryptology 1999; Satoh–Araki; Semaev;
Boneh–Shoup p. 620): when `q = p` the discrete log is computed in polynomial time; the cost is
taken as `(log₂ p + 1)^3`. -/
def smart (P : ECParams) : Option Fx :=
  if P.q = P.p then some (3 * lg (Nat.log2 P.p + 1)) else none

/-- The attacks on discrete log in the order-`q` subgroup of `E(F_p)`. For `k ≥ 2` the SexTNFS
constant `(32/9)^{1/3}` is applied to every `p` (pairing-friendly primes are often special in a
way `isSpecial` does not see). -/
def ecAttacks : List (AttackModel ECParams) :=
  [ ⟨"rho", fun P => rho P.q⟩,
    ⟨"bsgs", fun P => bsgs P.q⟩,
    ⟨"preprocessing", fun P => preprocessing P.q⟩,
    ⟨"smart-anomalous", smart⟩,
    ⟨"mov-nfs", mov nfs⟩,
    ⟨"mov-nfs-precomputation", mov nfsPrecomp⟩,
    ⟨"mov-snfs", fun P => if isSpecial P.p then mov snfs P else none⟩,
    ⟨"mov-extnfs", movExt tnfs⟩,
    ⟨"mov-sextnfs", movExt snfs⟩ ]

/-- **The security function of DL and CDH on the curve**: the floor of the cheapest attack of
`ecAttacks` on checked parameters, `0` otherwise. -/
def ecH (P : ECParams) : ℕ := if P.check then toBits (minBits ecAttacks P) else 0

/-- **Deciding DH triples with a pairing** (Joux–Nguyen 2003; Boneh–Shoup §15.4 and p. 690):
on a supersingular curve (embedding degree `1` or `2` when `p > 3`) a distortion map makes the
pairing non-degenerate on `⟨G⟩ × ⟨G⟩` and DDH is easy. Applied, conservatively, whenever the
embedding degree is at most `2`; cost taken as `(log₂ p + 1)^2`. -/
def pairingDDH (P : ECParams) : Option Fx :=
  match embeddingDegree P with
  | some k => if k ≤ 2 then some (2 * lg (Nat.log2 P.p + 1)) else none
  | none => none

/-- The attacks on DDH on the curve: those on DL, and the pairing test. -/
def ecDDHAttacks : List (AttackModel ECParams) :=
  ecAttacks ++ [⟨"pairing-ddh", pairingDDH⟩]

/-- **The security function of DDH on the curve.** -/
def ecDDH_H (P : ECParams) : ℕ := if P.check then toBits (minBits ecDDHAttacks P) else 0

/-! ### Cheon's attack on the power problem (static DH) -/

/-- The divisors `≤ D` of the product of the primes `fs` (with multiplicity). -/
def divisorsLE (D : ℕ) (fs : List ℕ) : List ℕ :=
  fs.foldl (fun ds f => (ds ++ (ds.map (· * f)).filter (· ≤ D)).dedup) [1]

/-- The minimum of a list of costs. -/
def listMin (xs : List Fx) : Option Fx := xs.foldr (fun x acc => optMin (some x) acc) none

/-- **Brown–Gallant–Cheon, `s ∣ q − 1`** (Brown–Gallant 2004, Cheon EUROCRYPT 2006;
Boneh–Shoup Exercise 16.3(a), p. 707, and §16.1.4, p. 689): from `g^{α^i}`, `i ≤ d`, and
`s ∣ q − 1`, `s ≤ d`, recover `α` in `√(q/s) + √s` group operations (`Õ` dropped). -/
def cheonMinus (q d : ℕ) (fqm1 : List ℕ) : Option Fx :=
  listMin ((divisorsLE d fqm1).map fun s =>
    Fx.log2Add (Fx.idiv (lg q - lg s) 2) (Fx.idiv (lg s) 2))

/-- **Brown–Gallant–Cheon, `s ∣ q + 1`** (Cheon 2006; Boneh–Shoup Exercise 16.3(b)): `√(q/s) + s`
group operations for `s ∣ q + 1`, `s ≤ d`. -/
def cheonPlus (q d : ℕ) (fqp1 : List ℕ) : Option Fx :=
  listMin ((divisorsLE d fqp1).map fun s => Fx.log2Add (Fx.idiv (lg q - lg s) 2) (lg s))

/-- Parameters of the `d`-power problem (`DLog.powerDL`) over a group family `P`: the group, the
number `d` of powers, and the prime factors of `q + 1` (with multiplicity; the certificate list
of the group must prove them prime). The factors of `q − 1` come from the certificate of `q`. -/
structure PowParams (P : Type) where
  /-- The group. -/
  grp : P
  /-- The number of powers `g^{α}, …, g^{α^d}` given. -/
  d : ℕ
  /-- The prime factors of `q + 1`. -/
  qp1Factors : List ℕ

/-- The factors of `q + 1` are certified primes multiplying to `q + 1`. -/
def qp1OK (cert : List PrattEntry) (q : ℕ) (fs : List ℕ) : Bool :=
  decide (fs.prod = q + 1) && fs.all (certifies cert)

/-- **Cheon with precomputation**: both steps of Cheon's attack are discrete logarithms in
subgroups of order `q/s` and `s` (of `Z_q^*` or `F_{q^2}^*`) with fixed bases, so the free
precomputation of the generic preprocessing attack (Remark 16.3; Bernstein–Lange 2013;
Corrigan-Gibbs–Kogan 2018), counted for plain DL in `preprocessing`, applies to each step:
`(q/s)^{1/3} + s^{1/3}` group operations (only the advice is charged). Applied to every divisor
`s ≤ d` of `q − 1` or `q + 1` (conservative for `q + 1`). -/
def cheonPre (q d : ℕ) (fs : List ℕ) : Option Fx :=
  listMin ((divisorsLE d fs).map fun s =>
    Fx.log2Add (Fx.idiv (lg q - lg s) 3) (Fx.idiv (lg s) 3))

/-- All Cheon variants. -/
def cheon (cert : List PrattEntry) (q d : ℕ) (fqp1 : List ℕ) : Option Fx :=
  optMin (optMin (cheonMinus q d (factorsPred cert q)) (cheonPlus q d fqp1))
    (optMin (cheonPre q d (factorsPred cert q)) (cheonPre q d fqp1))

/-- **The security function of the power problem in `Z_p^*`**: the DL attacks and Cheon's, on
checked parameters with a checked factorization of `q + 1` and `d ≥ 1`; `0` otherwise
(at `d = 0` the instance is empty and every exponent is a solution, so nothing is claimed). -/
def zpPowH (X : PowParams ZpParams) : ℕ :=
  if decide (1 ≤ X.d) && X.grp.check && qp1OK X.grp.cert X.grp.q X.qp1Factors then
    toBits (optMin (minBits zpAttacks X.grp) (cheon X.grp.cert X.grp.q X.d X.qp1Factors))
  else 0

/-- **The security function of the power problem on a curve.** -/
def ecPowH (X : PowParams ECParams) : ℕ :=
  if decide (1 ≤ X.d) && X.grp.check && qp1OK X.grp.cert X.grp.q X.qp1Factors then
    toBits (optMin (minBits ecAttacks X.grp) (cheon X.grp.cert X.grp.q X.d X.qp1Factors))
  else 0

end Estimate
end DLog
end Foundations
