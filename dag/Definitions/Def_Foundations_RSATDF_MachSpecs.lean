import Definitions.Def_Foundations_RSATDF_MachCommon

/-!
# The specifications of the four RSA trapdoor machines

`Foundations.RSATDF.machines_of_progs` is assembled from four machine existence statements, one
per algorithm of the trapdoor function scheme (`Def_Foundations_TDF`), each with a polynomial
bound on `time + descLen`:

* `FSpec`: `F(pk, x) = x^e mod n` on `pk = natWord (2ℓ) n`, `x = natWord (2ℓ) x`, `x < n`
  (deterministic);
* `SSpec`: `Samp(pk)` has the law of the `x`-loop `xLoop rp n T` (`0` on failure);
* `ISpec`: `I(sk, y) = y^d mod n` on `sk = skWord rp n d` and `y = natWord (2ℓ) v`, `v < n`
  (`0` when `T = 0`), and on **every** word `y` some `2ℓ`-bit value `z < n` (`0` when `T = 0`)
  (deterministic);
* `GSpec`: `G()` has the law of `pairSampler rp T fb` mapped to
  `(natWord (2ℓ) (pq), skWord rp (pq) (dOf (p, q)))`, where `e · dOf (p, q) ≡ 1 (mod (p−1)(q−1))`
  for every pair of distinct good primes.
-/

namespace Foundations.RSATDF.MachSpecs

open SigabaNeo Foundations RSA MachCommon

/-- The machine for `F`. -/
def FSpec : Prop :=
  ∃ C d : ℕ, ∀ (tp : TDF.Params) (rp : RSA.Params), 3 ≤ rp.primeBits →
    ∃ M : Machine, M.Deterministic ∧
      M.time + M.descLen ≤ C * (rp.primeBits + tp.secBits + rp.e.size + 1) ^ d ∧
      ∀ n x : ℕ, 1 ≤ n → n < 2 ^ (2 * rp.primeBits) → x < n →
        M.run (encodeTuple [TDF.paramsWord tp, natWord (2 * rp.primeBits) n,
            natWord (2 * rp.primeBits) x]) =
          PMF.pure (encodeTuple [natWord (2 * rp.primeBits) (x ^ rp.e % n)])

/-- The machine for `Samp`. -/
def SSpec : Prop :=
  ∃ C d : ℕ, ∀ (tp : TDF.Params) (rp : RSA.Params) (T : ℕ), 3 ≤ rp.primeBits →
    ∃ M : Machine,
      M.time + M.descLen ≤ C * (rp.primeBits + T + tp.secBits + rp.e.size + 1) ^ d ∧
      ∀ n : ℕ, 1 ≤ n → n < 2 ^ (2 * rp.primeBits) →
        M.run (encodeTuple [TDF.paramsWord tp, natWord (2 * rp.primeBits) n]) =
          (RSATDF.xLoop rp n T).map fun ox => encodeTuple [natWord (2 * rp.primeBits) (ox.getD 0)]

/-- The machine for `I`. -/
def ISpec : Prop :=
  ∃ C d : ℕ, ∀ (tp : TDF.Params) (rp : RSA.Params) (T : ℕ), 3 ≤ rp.primeBits →
    ∃ M : Machine, M.Deterministic ∧
      M.time + M.descLen ≤ C * (rp.primeBits + T + tp.secBits + rp.e.size + 1) ^ d ∧
      (∀ n dd v : ℕ, 1 ≤ n → n < 2 ^ (2 * rp.primeBits) → dd < 2 ^ dWidth rp → v < n →
        M.run (encodeTuple [TDF.paramsWord tp, skWord rp n dd, natWord (2 * rp.primeBits) v]) =
          PMF.pure (encodeTuple [natWord (2 * rp.primeBits) (if T = 0 then 0 else v ^ dd % n)])) ∧
      (∀ (n dd : ℕ) (y : List Bool), 1 ≤ n → n < 2 ^ (2 * rp.primeBits) → dd < 2 ^ dWidth rp →
        ∃ z, z < n ∧ (T = 0 → z = 0) ∧
          M.run (encodeTuple [TDF.paramsWord tp, skWord rp n dd, y]) =
            PMF.pure (encodeTuple [natWord (2 * rp.primeBits) z]))

/-- The machine for `G`. -/
def GSpec : Prop :=
  ∃ C d : ℕ, ∀ (tp : TDF.Params) (rp : RSA.Params) (T : ℕ) (fb : ℕ × ℕ),
    fb ∈ RSA.primePairs rp.primeBits rp.e → RSA.Admissible rp →
    ∃ (M : Machine) (dOf : ℕ × ℕ → ℕ),
      M.time + M.descLen ≤ C * (rp.primeBits + T + tp.secBits + rp.e.size + 1) ^ d ∧
      (∀ pq ∈ RSA.primePairs rp.primeBits rp.e,
        dOf pq < 2 ^ dWidth rp ∧ rp.e * dOf pq % ((pq.1 - 1) * (pq.2 - 1)) = 1) ∧
      M.run (encodeTuple [TDF.paramsWord tp]) =
        (RSATDF.pairSampler rp T fb).map fun pq =>
          encodeTuple [natWord (2 * rp.primeBits) (pq.1 * pq.2),
            skWord rp (pq.1 * pq.2) (dOf pq)]

end Foundations.RSATDF.MachSpecs
