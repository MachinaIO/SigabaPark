import Definitions.Def_Foundations_Impl_NMAC
import Definitions.Def_Foundations_PRG

/-!
# The two-key nest and HMAC from a compression function (Boneh–Shoup Section 8.7)

Boneh–Shoup (v0.6), Section 8.7 (pp. 307–310). `H` is a Merkle–Damgård hash built from a
compression function `h : {0,1}^c × {0,1}^b → {0,1}^c` (the book's `n`-bit chaining variable and
`ℓ`-bit message block; here `c` and `b`), with initial value `IV ∈ {0,1}^c`. Two PRFs are derived
from `h` (8.6):

  `hbot(k, m) := h(k, m)` over `({0,1}^c, {0,1}^b, {0,1}^c)`,
  `htop(k, m) := h(m, k)` over `({0,1}^b, {0,1}^c, {0,1}^c)`.

* **The two-key nest** (Section 8.7.1, Fig. 8.9): `F_nest((k₁, k₂), M) := H(k₂ ‖ H(k₁ ‖ M))`, keys
  `k₁, k₂ ∈ {0,1}^b`. Opened up: `t := h*(IV, k₁ ‖ M)` (the cascade of `h` from `IV` over the
  blocks), and the output is `h*(IV, k₂ ‖ (t ‖ PB_out)) = h(h(IV, k₂), t ‖ PB_out)`.
  The book: if `hbot` and `htop` are secure PRFs, the two-key nest is a secure PRF, because
  `k'ᵢ = htop(kᵢ, IV)` may be replaced by random keys and what remains is NMAC applied to `hbot`
  (Fig. 8.10). `nestFun_eq` proves the identity
  `F_nest((k₁, k₂), M) = NMAC_hbot((htop(k₁, IV), htop(k₂, IV)), M)`.
* **HMAC** (Section 8.7.2): the two-key nest with `k₁ := k ⊕ ipad`, `k₂ := k ⊕ opad` for a single
  key `k ∈ {0,1}^b`. The book: since `k'₁, k'₂` are related, one needs "that `htop` remains a PRF
  under a related key attack" (Bellare–Kohno). What the proof uses of that assumption is that the
  **derived key pair** `(htop(k ⊕ ipad, IV), htop(k ⊕ opad, IV))` is pseudorandom for a uniform
  `k`, i.e. that the map `kdFun : {0,1}^b → {0,1}^{2c}`, `k ↦ h(IV, k ⊕ ipad) ‖ h(IV, k ⊕ opad)`,
  is a secure PRG (`Foundations.PRG`); `hmacFun_eq` proves `HMAC(k, M) = NMAC_hbot(kdFun(k), M)`.

## Modelling choices

* Messages are block sequences `M = (m₁, …, m_s) ∈ X^{≤ℓ}` with `X = {0,1}^b`, as for NMAC; the
  Merkle–Damgård padding `PB_in` of the inner hash is part of the encoding of the message into
  blocks (the book: "a bit-wise version of NMAC, obtained from the block-wise version via padding
  (as discussed in Section 6.8)"). The outer padding `PB_out` is the fixed word `fpad` of `b − c`
  bits (`t ‖ PB_out` is one block, the book's assumption that `c` is significantly smaller than
  `b`): it is NMAC's embedding `t ↦ t ‖ fpad`.
* HMAC keys are exactly `b` bits (the book's keys of arbitrary length are first hashed or padded to
  one block; that step is not modelled). `ipad`, `opad` are any fixed words of `b` bits.
* The compression function is a function `hf` on words (`hf t a = h(t, a)`); the PRF machines `hb`
  (of `hbot`), `ht` (of `htop`) and the PRG machine `g` (of `kdFun`) compute it on the right
  lengths (`IsBot`, `IsTop`, `IsKD`).
-/

namespace Foundations.HMAC

open SigabaNeo

/-- The setting: chaining variables of `c` bits, blocks of `b` bits, messages of at most `ℓ`
blocks, the initial value `IV`, the outer padding `fpad` and the HMAC pads. -/
structure Setting where
  /-- `c`: chaining variables lie in `{0,1}^c`. -/
  chainLen : ℕ
  /-- `b`: message blocks lie in `{0,1}^b`. -/
  blockLen : ℕ
  /-- `ℓ`: messages have at most `ℓ` blocks. -/
  maxBlocks : ℕ
  /-- `IV ∈ {0,1}^c`. -/
  iv : List Bool
  /-- `PB_out` (NMAC's `fpad`), of `b − c` bits. -/
  fpad : List Bool
  /-- `ipad ∈ {0,1}^b`. -/
  ipad : List Bool
  /-- `opad ∈ {0,1}^b`. -/
  opad : List Bool

variable (s : Setting)

/-! ### Parameters -/

/-- `hbot` over `({0,1}^c, {0,1}^b, {0,1}^c)` with `λ` bits. -/
def botParams (secBits : ℕ) : PRF.Params :=
  { secBits := secBits, keyLen := s.chainLen, inLen := s.blockLen, outLen := s.chainLen }

/-- `htop` over `({0,1}^b, {0,1}^c, {0,1}^c)` with `λ` bits. -/
def topParams (secBits : ℕ) : PRF.Params :=
  { secBits := secBits, keyLen := s.blockLen, inLen := s.chainLen, outLen := s.chainLen }

/-- The key derivation of HMAC as a PRG `{0,1}^b → {0,1}^{2c}` with `λ` bits. -/
def kdParams (secBits : ℕ) : PRG.Params :=
  { secBits := secBits, seedLen := s.blockLen, outLen := s.chainLen + s.chainLen }

/-- The two-key nest over `(({0,1}^b)², X^{≤ℓ}, {0,1}^c)` with `λ'` bits. -/
def nestParams (secBits' : ℕ) : PrefixFreePRF.Params :=
  { secBits := secBits', keyLen := s.blockLen + s.blockLen, blockLen := s.blockLen,
    outLen := s.chainLen, maxBlocks := s.maxBlocks }

/-- HMAC over `({0,1}^b, X^{≤ℓ}, {0,1}^c)` with `λ'` bits. -/
def hmacParams (secBits' : ℕ) : PrefixFreePRF.Params :=
  { secBits := secBits', keyLen := s.blockLen, blockLen := s.blockLen,
    outLen := s.chainLen, maxBlocks := s.maxBlocks }

/-- NMAC applied to `hbot`, over `(({0,1}^c)², X^{≤ℓ}, {0,1}^c)` with `λ'` bits. -/
def nmacBotParams (secBits secBits' : ℕ) : PrefixFreePRF.Params :=
  NMAC.nmacParams (botParams s secBits) s.maxBlocks secBits'

/-! ### The constructions -/

/-- Bitwise xor of two words. -/
def xorW (k p : List Bool) : List Bool := List.zipWith Bool.xor k p

/-- **The two-key nest** `h*(IV, k₂ ‖ (h*(IV, k₁ ‖ M) ‖ PB_out))`, `k₁ = k[0 .. b)`,
`k₂ = k[b ..)`. -/
def nestFun (hf : List Bool → List Bool → List Bool) (k : List Bool) (xs : List (List Bool)) :
    List Bool :=
  NMAC.cascade hf s.iv
    [k.drop s.blockLen, NMAC.cascade hf s.iv (k.take s.blockLen :: xs) ++ s.fpad]

/-- **HMAC**: the two-key nest with the keys `k ⊕ ipad`, `k ⊕ opad`. -/
def hmacFun (hf : List Bool → List Bool → List Bool) (k : List Bool) (xs : List (List Bool)) :
    List Bool :=
  nestFun s hf (xorW k s.ipad ++ xorW k s.opad) xs

/-- The derived keys of the nest: `htop(k₁, IV) ‖ htop(k₂, IV)`. -/
def derive (hf : List Bool → List Bool → List Bool) (k : List Bool) : List Bool :=
  hf s.iv (k.take s.blockLen) ++ hf s.iv (k.drop s.blockLen)

/-- The key derivation of HMAC: `htop(k ⊕ ipad, IV) ‖ htop(k ⊕ opad, IV)`. -/
def kdFun (hf : List Bool → List Bool → List Bool) (k : List Bool) : List Bool :=
  hf s.iv (xorW k s.ipad) ++ hf s.iv (xorW k s.opad)

/-! ### The laws -/

/-- `hb` computes `hbot(k, m) = h(k, m)`. -/
def IsBot (secBits : ℕ) (hf : List Bool → List Bool → List Bool) (hb : Impl PRF.sig) : Prop :=
  NMAC.Computes (botParams s secBits) hb hf

/-- `ht` computes `htop(k, m) = h(m, k)`. -/
def IsTop (secBits : ℕ) (hf : List Bool → List Bool → List Bool) (ht : Impl PRF.sig) : Prop :=
  NMAC.Computes (topParams s secBits) ht fun k m => hf m k

/-- `g` computes the key derivation `kdFun` on seeds of `b` bits. -/
def IsKD (secBits : ℕ) (hf : List Bool → List Bool → List Bool) (g : Impl PRG.sig) : Prop :=
  ∀ k : List Bool, k.length = s.blockLen → PRG.gen (kdParams s secBits) g k = PMF.pure (kdFun s hf k)

/-- **The laws of the two-key nest** on keys of `2b` bits and inputs in `X^{≤ℓ}`. -/
def IsNest (secBits' : ℕ) (hf : List Bool → List Bool → List Bool) (impl : Impl PRF.sig) : Prop :=
  ∀ (k : List Bool) (xs : List (List Bool)), k.length = s.blockLen + s.blockLen →
    PrefixFreePRF.IsInput (nestParams s secBits') xs →
    PrefixFreePRF.eval (nestParams s secBits') impl k xs = PMF.pure (nestFun s hf k xs)

/-- **The laws of HMAC** on keys of `b` bits and inputs in `X^{≤ℓ}`. -/
def IsHMAC (secBits' : ℕ) (hf : List Bool → List Bool → List Bool) (impl : Impl PRF.sig) : Prop :=
  ∀ (k : List Bool) (xs : List (List Bool)), k.length = s.blockLen →
    PrefixFreePRF.IsInput (hmacParams s secBits') xs →
    PrefixFreePRF.eval (hmacParams s secBits') impl k xs = PMF.pure (hmacFun s hf k xs)

/-! ### The nest is NMAC on derived keys -/

theorem nmacFun_append (hf : List Bool → List Bool → List Bool) (u v : List Bool)
    (hu : u.length = s.chainLen) (xs : List (List Bool)) :
    NMAC.nmacFun hf s.chainLen s.fpad (u ++ v) xs = hf v (NMAC.cascade hf u xs ++ s.fpad) := by
  unfold NMAC.nmacFun
  rw [← hu, List.take_left, List.drop_left]

/-- **Fig. 8.9 is Fig. 8.10**: the two-key nest is NMAC applied to `hbot` with the keys
`htop(k₁, IV)`, `htop(k₂, IV)`. -/
theorem nestFun_eq (hf : List Bool → List Bool → List Bool) (k : List Bool)
    (hl : (hf s.iv (k.take s.blockLen)).length = s.chainLen) (xs : List (List Bool)) :
    nestFun s hf k xs = NMAC.nmacFun hf s.chainLen s.fpad (derive s hf k) xs := by
  unfold derive
  rw [nmacFun_append s hf _ _ hl]
  rfl

/-- **HMAC is NMAC applied to `hbot` with the derived key pair `kdFun(k)`.** -/
theorem hmacFun_eq (hf : List Bool → List Bool → List Bool) (k : List Bool)
    (hk : (xorW k s.ipad).length = s.blockLen)
    (hl : (hf s.iv (xorW k s.ipad)).length = s.chainLen) (xs : List (List Bool)) :
    hmacFun s hf k xs = NMAC.nmacFun hf s.chainLen s.fpad (kdFun s hf k) xs := by
  unfold kdFun hmacFun nestFun
  rw [nmacFun_append s hf _ _ hl, List.take_left' hk, List.drop_left' hk]
  rfl

end Foundations.HMAC
