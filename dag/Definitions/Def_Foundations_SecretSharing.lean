import Definitions.Def_Foundations_Game

/-!
# Threshold secret sharing

Boneh–Shoup, *A Graduate Course in Applied Cryptography* (v0.6), Section 22.1: a `t`-out-of-`N`
secret sharing scheme `(G, C)` over a finite secret space `Z` (Definition 22.1, p. 926, with its
correctness requirement, p. 927) and its security (Definition 22.2, p. 927). The primitive
`SecretSharing Z p` asks for correctness and security at the parameters `p = (N, t)`.

**Spaces.** The secret space `Z` is a finite set fixed outside the primitive, as the relation of
`Def_WE` is: a type with an injective encoding as words and a description given to the algorithms
(for Shamir's scheme over `ℤ_q`, Section 22.1.1, `Z = ZMod q`, the encoding the binary
representation and the description `q`). The share space `Z'` is the implementation's: shares are
arbitrary words.

**Algorithms.**

| Algorithm | Inputs | Outputs | Randomized |
| --- | --- | --- | --- |
| `G` | `α` | `shares` | yes |
| `C` | `J`, `sharesJ` | `α` | no |

Each receives first the parameters `(1^N, 1^t, desc)`. `G(N, t, α)` outputs the `N` shares
`(α₁, …, α_N)` as one variable, the tuple `encodeTuple [α₁, …, α_N]` (a primitive's signature
cannot have a number of output variables that depends on `N`); an output that is not a tuple of
`N` words is a failure of correctness. `C(J, {α_j}_{j ∈ J})` receives `J ⊆ {1, …, N}` as
`encFinset J` and the shares `α_j` for `j ∈ J` in increasing order of `j`, as a tuple.

**Propositions.**

1. `Correct` (Definition 22.1): for every `α ∈ Z`, every output `(α₁, …, α_N)` that `G(N, t, α)`
   may produce, and every `J ⊆ {1, …, N}` with `|J| = t`, `C(J, {α_j}_{j∈J}) = α`.
2. `Secure` (Definition 22.2, perfect privacy): for every `α, α' ∈ Z` and every `J ⊆ {1, …, N}`
   with `|J| = t − 1`, the law of `G(N, t, α)[J]` equals the law of `G(N, t, α')[J]`. The
   definition is unconditional, so there is no `λ`.

**Parameters.** The book quantifies over all "allowable" `0 < t ≤ N` of a scheme; here `N` and `t`
are the fixed parameters of the primitive (one primitive per allowable pair), with `0 < t ≤ N`
part of `Params`.

**Notes.** `Secure` compares the laws of `G(N, t, α)[J]` as `Option` values, where `none` means
that the whole output failed to decode as an `N`-tuple: an event that depends on shares outside
`J`. Together with `Correct`, which forces decoding, this is the book's notion; on its own it is
slightly stronger. `Z` is not required to be finite (the book's secret space is); a non-finite `Z`
is allowed but no scheme of the book is of that kind.

**Cost.** The steps of one run each of `G` and `C` at their worst case, plus the description
length of each machine.
-/

namespace Foundations

open SigabaNeo

namespace SecretSharing

/-- The secret space `Z`: a set of secrets with an injective encoding and the description given to
the algorithms. -/
structure SecretSpace where
  /-- The secrets. -/
  Z : Type
  /-- The encoding of secrets. -/
  encZ : Z ↪ List Bool
  /-- The description given to the algorithms. -/
  desc : List Bool

/-- The parameters: `N` shares, threshold `t`, with `0 < t ≤ N`. -/
structure Params where
  /-- `N`: the number of shares. -/
  n : ℕ
  /-- `t`: the number of shares that recover the secret. -/
  t : ℕ
  /-- `0 < t`. -/
  t_pos : 0 < t
  /-- `t ≤ N`. -/
  t_le : t ≤ n

/-- The algorithms: `G` (`0`) and `C` (`1`). -/
abbrev Alg := Fin 2

/-- `G`, the algorithm `0`. -/
def Alg.share : Alg := 0

/-- `C`, the algorithm `1`. -/
def Alg.combine : Alg := 1

/-- The signatures of the algorithms. -/
def sig (a : Alg) : AlgSig :=
  if a = Alg.share then
    { name := "G", inputs := ["α"], outputs := ["shares"], randomized := true }
  else
    { name := "C", inputs := ["J", "sharesJ"], outputs := ["α"], randomized := false }

variable (Z : SecretSpace)

/-- The encoded parameters given to every algorithm: `(1^N, 1^t, desc)`. -/
def paramsWord (p : Params) : List Bool :=
  encodeTuple [unary p.n, unary p.t, Z.desc]

/-- `J` is a subset of `{1, …, N}` of size `k`. -/
def IsIndexSet (p : Params) (k : ℕ) (J : Finset ℕ) : Prop :=
  J ⊆ Finset.Icc 1 p.n ∧ J.card = k

/-- The shares `α_j` for `j ∈ J`, in increasing order of `j`, from the output of `G`; `none` if
the output is not a tuple of `N` words. -/
noncomputable def restrict (p : Params) (J : Finset ℕ) (w : List Bool) :
    Option (List (List Bool)) :=
  (decodeArgs p.n w).map fun xs => (J.sort (· ≤ ·)).map fun j => xs.getD (j - 1) []

section Algorithms

variable {Z} (p : Params) (impl : Impl sig)

/-- `G(N, t, α)`: the law of the tuple of shares. -/
noncomputable def share (α : Z.Z) : PMF (List Bool) :=
  out1 impl Alg.share (paramsWord Z p) [Z.encZ α]

/-- `C(J, {α_j}_{j ∈ J})`: the law of its output (a point mass: `C` is deterministic). -/
noncomputable def combine (J : Finset ℕ) (sharesJ : List (List Bool)) : PMF (List Bool) :=
  out1 impl Alg.combine (paramsWord Z p) [encFinset J, encodeTuple sharesJ]

/-- The law of `G(N, t, α)[J]`. -/
noncomputable def sharesAtLaw (α : Z.Z) (J : Finset ℕ) : PMF (Option (List (List Bool))) :=
  (share p impl α).map (restrict p J)

end Algorithms

/-- Correctness (Definition 22.1): every output of `G(N, t, α)` is a tuple of `N` shares, and for
every `t`-subset `J` of `{1, …, N}`, `C(J, {α_j}_{j∈J}) = α` with probability `1`. -/
def Correct (p : Params) (impl : Impl sig) : Prop :=
  ∀ (α : Z.Z), ∀ w ∈ (share p impl α).support, ∀ J : Finset ℕ, IsIndexSet p p.t J →
    ∃ sharesJ, restrict p J w = some sharesJ ∧ combine (Z := Z) p impl J sharesJ (Z.encZ α) = 1

/-- Security (Definition 22.2): for every two secrets and every `(t − 1)`-subset `J` of
`{1, …, N}`, the shares indexed by `J` have the same law. -/
def Secure (p : Params) (impl : Impl sig) : Prop :=
  ∀ (α α' : Z.Z) (J : Finset ℕ), IsIndexSet p (p.t - 1) J →
    sharesAtLaw p impl α J = sharesAtLaw p impl α' J

/-- The cost: one run each of `G` and `C` at their worst-case steps, plus the description length
of each machine. -/
def cost (impl : Impl sig) : ℕ :=
  (impl.machine Alg.share).time + (impl.machine Alg.combine).time +
    ((impl.machine Alg.share).descLen + (impl.machine Alg.combine).descLen)

/-- Sanity: a `t`-subset of `{1, …, N}` exists, so correctness is not vacuous. -/
theorem exists_indexSet (p : Params) : ∃ J, IsIndexSet p p.t J :=
  ⟨Finset.Icc 1 p.t, fun j hj => by
      simp only [Finset.mem_Icc] at hj ⊢
      exact ⟨hj.1, hj.2.trans p.t_le⟩,
    by simp⟩

end SecretSharing

/-- A `t`-out-of-`N` secret sharing scheme over `Z` at the parameters `p`: correctness (`0`) and
security (`1`). -/
def SecretSharing (Z : SecretSharing.SecretSpace) (p : SecretSharing.Params) : Primitive where
  Params := SecretSharing.Params
  params := p
  encodeParams := SecretSharing.paramsWord Z
  Alg := SecretSharing.Alg
  sig := SecretSharing.sig
  PropIndex := Fin 2
  prop i p impl :=
    if i = 0 then SecretSharing.Correct Z p impl else SecretSharing.Secure Z p impl
  cost _ impl := SecretSharing.cost impl

end Foundations
