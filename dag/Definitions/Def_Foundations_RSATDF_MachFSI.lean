import Definitions.Def_Foundations_RSATDF_MachCommon
import Definitions.Def_Foundations_RSATDF_MachSpecs
import Definitions.Def_Foundations_RSATDF_MachFSI_I
import Definitions.Def_Foundations_RSATDF_MachFSI_S

/-!
# Explicit machines for the RSA trapdoor function: `F`, `Samp`, `I`

Boneh–Shoup v0.6, Section 10.3 (the RSA trapdoor permutation): three of the four algorithms of the
RSA trapdoor function scheme as explicit tape machines with polynomial cost, on the inputs of
`Def_Foundations_TDF` (`encodeTuple (paramsWord tp :: args)`), all built on the 42-tape shape
`SchnorrM.machB t setup core post n` of `Def_Foundations_Schnorr_Machines` (bounded loader,
`t` coins first, loop-free setup, `NoGrow` core, loop-free output):

* `machF_exists` (`Def_Foundations_RSATDF_MachFSI_F`): `F(pk, x) = x^e mod n`; deterministic;
  `time + descLen ≤ costF · (ℓ + λ + size e + 1)^4`.
* `machS_exists` (`Def_Foundations_RSATDF_MachFSI_S`): `Samp(pk)` draws `2ℓ · T` coins and scans
  `T` blocks of `2ℓ` bits for the first one below `n` (`0` if none): its law is exactly
  `(xLoop rp n T).map (natWord (2ℓ) ∘ getD 0)`; `time + descLen ≤ costF · (ℓ + T + λ + size e + 1)^8`.
* `machI_exists` (`Def_Foundations_RSATDF_MachFSI_I`): `I(sk, y) = y^d mod n` for `T ≥ 1` (the
  constant `0` machine for `T = 0`); deterministic; on **every** word `y` it outputs the `2ℓ`-bit
  word of some `z < n` (`y` is read as at most `2ℓ` payload bits and reduced mod `n`);
  `time + descLen ≤ costF · (ℓ + T + λ + size e + 1)^4`.

The shared modular-exponentiation core (`mulModP` then `powModP`) is in
`Def_Foundations_RSATDF_MachFSI_Core`. `fSpec`, `sSpec`, `iSpec` restate the three results as the
specifications `MachSpecs.FSpec`, `MachSpecs.SSpec`, `MachSpecs.ISpec`.
-/

namespace Foundations.RSATDF.FSI

open SigabaNeo Foundations RSA MachCommon

theorem machF_exists : ∃ C d : ℕ, ∀ (tp : TDF.Params) (rp : RSA.Params), 3 ≤ rp.primeBits →
    ∃ M : Machine, M.Deterministic ∧
      M.time + M.descLen ≤ C * (rp.primeBits + tp.secBits + rp.e.size + 1) ^ d ∧
      ∀ n x : ℕ, 1 ≤ n → n < 2 ^ (2 * rp.primeBits) → x < n →
        M.run (encodeTuple [TDF.paramsWord tp, natWord (2 * rp.primeBits) n,
            natWord (2 * rp.primeBits) x]) =
          PMF.pure (encodeTuple [natWord (2 * rp.primeBits) (x ^ rp.e % n)]) :=
  machF_exists_aux

theorem machS_exists : ∃ C d : ℕ, ∀ (tp : TDF.Params) (rp : RSA.Params) (T : ℕ), 3 ≤ rp.primeBits →
    ∃ M : Machine,
      M.time + M.descLen ≤ C * (rp.primeBits + T + tp.secBits + rp.e.size + 1) ^ d ∧
      ∀ n : ℕ, 1 ≤ n → n < 2 ^ (2 * rp.primeBits) →
        M.run (encodeTuple [TDF.paramsWord tp, natWord (2 * rp.primeBits) n]) =
          (RSATDF.xLoop rp n T).map fun ox => encodeTuple [natWord (2 * rp.primeBits) (ox.getD 0)] :=
  machS_exists_aux

theorem machI_exists : ∃ C d : ℕ, ∀ (tp : TDF.Params) (rp : RSA.Params) (T : ℕ), 3 ≤ rp.primeBits →
    ∃ M : Machine, M.Deterministic ∧
      M.time + M.descLen ≤ C * (rp.primeBits + T + tp.secBits + rp.e.size + 1) ^ d ∧
      (∀ n dd v : ℕ, 1 ≤ n → n < 2 ^ (2 * rp.primeBits) → dd < 2 ^ dWidth rp → v < n →
        M.run (encodeTuple [TDF.paramsWord tp, skWord rp n dd, natWord (2 * rp.primeBits) v]) =
          PMF.pure (encodeTuple [natWord (2 * rp.primeBits) (if T = 0 then 0 else v ^ dd % n)])) ∧
      (∀ (n dd : ℕ) (y : List Bool), 1 ≤ n → n < 2 ^ (2 * rp.primeBits) → dd < 2 ^ dWidth rp →
        ∃ z, z < n ∧ (T = 0 → z = 0) ∧
          M.run (encodeTuple [TDF.paramsWord tp, skWord rp n dd, y]) =
            PMF.pure (encodeTuple [natWord (2 * rp.primeBits) z])) :=
  machI_exists_aux

theorem fSpec : MachSpecs.FSpec := machF_exists
theorem sSpec : MachSpecs.SSpec := machS_exists
theorem iSpec : MachSpecs.ISpec := machI_exists

end Foundations.RSATDF.FSI
