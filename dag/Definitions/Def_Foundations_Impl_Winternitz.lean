import Definitions.Def_Foundations_Lamport_SecurityN
import Definitions.Def_Foundations_Winternitz_Encoding

/-!
# Winternitz one-time signatures over a function one-way on `d` iterates

Boneh–Shoup, *A Graduate Course in Applied Cryptography* (v0.6), Section 14.3 (pp. 589–593): the
Winternitz scheme `S_win` over a function `f : X → X` and a domination free function
`P : M → I_d^N` (Definition 14.4), and **Theorem 14.4** (p. 592): if `f` is one-way on `d`
iterates (Attack Game 14.1, Definition 14.5) and `P` is domination free, `S_win` is a secure
one-time signature, with

  `SIGadv[A, S_win] ≤ N d · iOWadv[B_f, f, d]` (the first term of (14.2)).

This file is the probabilistic core for the primitives `Foundations.IterOneWay`
(`Def_Foundations_KDF`) and `Foundations.QTimeSignature 1` (`Def_Foundations_Signature`), for
**any** implementation whose algorithms have the Winternitz laws at the honest keys
(`IsWinternitzN`, as `Lamport.IsLamportN`: clocked machines cannot read unbounded keys) and **any**
domination free `P` mapping into `I_d^N` (the book's checksum encoding is
`Def_Foundations_Winternitz_Encoding`, Lemma 14.5). It mirrors `Def_Foundations_Impl_Lamport`
and `Def_Foundations_Lamport_SecurityN`; the Lamport scheme is the case `d = 1` (with `P` the
"`2i + mᵢ`" encoding, up to the layout of the key).

## The scheme (`Params`: `λ` = `secBits`, `n` = `len`, `d` = `iters`, `v` = `msgLen`,
`N` = `chains`, the book's `n`)

Messages are the words of `v` bits. `F = f^{(d)}` (`f^[d]`).

| Algorithm | Law |
| --- | --- |
| `G()` | `xs ←R ({0,1}^n)^N`; `pk = ⟨F(x₀), …, F(x_{N−1})⟩`, `sk = ⟨xs⟩` |
| `S(sk, m)` | `s = P(m)`; `σ = ⟨f^{(s₀)}(x₀), …, f^{(s_{N−1})}(x_{N−1})⟩` (`sigVals`) |
| `V(pk, m, σ)` | accept iff `σ = ⟨σ₀, …, σ_{N−1}⟩`, `σᵢ ∈ {0,1}^n`, `f^{(d − sᵢ)}(σᵢ) = yᵢ` (`Accepts`) |

The book compresses `sk` with a PRG and `pk` with a collision resistant hash (the other two terms
of (14.2)); as in the Lamport files, keys are stored in full here, so the bound has only the
one-wayness term.

## A correction: the theorem needs `f` injective on `{0,1}^n`

Theorem 14.4 as stated (for every `f` one-way on `d` iterates) is **not** implied by its proof
idea and appears false in general: from a revealed chain value `f^{(s)}(x)` a forger may produce
`σ'` at a lower level `ℓ < s` whose chain `f^{(t)}(σ')` *merges* with the true chain only above
level `s` (`f^{(d−ℓ)}(σ') = f^{(d)}(x)` but `f^{(s−ℓ)}(σ') ≠ f^{(s)}(x)`). Such a forgery inverts
`f` only at a level above `s`, where the reduction cannot embed its challenge (it must answer the
signature at level `s`), and nothing in Attack Game 14.1 excludes it (a function with an easy
"second branch" `b(u)`, `f(b(u)) = f(u)`, with easily computable `f`-preimages of `b(u)` is
one-way on iterates but breaks the scheme). Exercise 14.15 has the same gap. We therefore assume
that `f` is **injective on `{0,1}^n`** (a permutation, the case of Exercise 14.16(c)); then
`f^{(d−ℓ)}(σ') = f^{(d)}(x)` forces `σ' = f^{(ℓ)}(x)` and the book's argument goes through with the
book's factor `N d`.

## The reduction (Theorem 14.4)

Positions are `j < N d`, `j = a d + (L − 1)`: chain `a = ⌊j/d⌋` (`chainOf`), level
`L = (j mod d) + 1 ∈ {1, …, d}` (`levelOf`). `B`: sample `j ← ρ` (fair coins:
`NumberKit.expSampler (N d) t`), `xs ←R ({0,1}^n)^N`, query `1^L` and get `y = f^{(L)}(x)`, run
`A` on the public key `(xs.map F).set a (f^{(d−L)}(y))` (`simPk`), answer its signing query `m`
with the signature in which chain `a` is `f^{(sₐ − L)}(y)` (`simAns`), unless `sₐ < L` (`Needs`:
`B` cannot answer, the empty word), and output entry `a` of the forgery's signature if `A`'s
output is canonical (`post`, as `Lamport.postN`). `ReductionLaw` is the exact joint law of `B`'s
output and the challenger's state.

**The bound** (`oneTimeSecure_of_reduction`): if `g` computes an `f` injective and
length-preserving on `{0,1}^n` and is one-way on `d` iterates with `k` bits, `P` is domination
free into `I_d^N`, `ρ` gives every position `j < N d` probability at least `1/c`, and every `A`
has a `B` with the reduction law and `cost B ≤ F · cost A`, then the implementation is a secure
one-time signature with `λ` bits whenever `2^λ · c · F ≤ 2^k`:
`SIGadv[A] ≤ c · iOWadv[B]`. With fair coins `c = posFactor (N d) t` (`= N d` when `N d ∣ 2^t`,
the book's factor `n d`).

**Proof** (`forge_le_iow`). A winning forgery `(m', σ')` against a log with at most one message
`m ≠ m'`: since `P(m')` does not dominate `P(m)` (or, without a query, some other message), some
chain `a` has `ℓ = P(m')ₐ < P(m)ₐ ≤ d`; the position `j` with chain `a` and level `L = ℓ + 1` is
*good* (`win_imp_good`): no query needs it, and by injectivity `σ'ₐ = f^{(ℓ)}(xₐ)`, an
`f`-preimage of `f^{(L)}(xₐ)` (`good_imp_owWin`). Union bound over the `N d` positions; for fixed
`j` the real and the simulated signing oracles are identical until a query needs `j`
(`identicalUntilBad`); `B`'s law, after resampling the unused base `xₐ`
(`Lamport.uniformWords_resample`), is the simulation with `xₐ` the challenger's `x`.

**Correctness** (`correct_of_isWinternitzN`): `f^{(d−sᵢ)}(f^{(sᵢ)}(xᵢ)) = f^{(d)}(xᵢ)`.
-/

namespace Foundations.Winternitz

open SigabaNeo Cslib
open scoped ENNReal

/-! ### Parameters -/

/-- The parameters of the Winternitz scheme. -/
structure Params where
  /-- `λ`: the bits of one-time security claimed for the signature scheme. -/
  secBits : ℕ
  /-- `n`: `X = {0,1}^n`. -/
  len : ℕ
  /-- `d`: the length of the hash chains (`d + 1` values each). -/
  iters : ℕ
  /-- `v`: messages are the words of `v` bits. -/
  msgLen : ℕ
  /-- `N` (the book's `n`): the number of chains. -/
  chains : ℕ

/-- The signature scheme's parameters: `λ` bits, messages `{0,1}^v`. -/
def sigParams (p : Params) : Signature.Params :=
  { secBits := p.secBits, msgLens := {p.msgLen} }

/-- The parameters of `f`: `k` bits, `X = {0,1}^n`, `d` iterates. -/
def owParams (k : ℕ) (p : Params) : IterOneWay.Params :=
  { secBits := k, len := p.len, iters := p.iters }

theorem isMsg_sigParams {p : Params} {m : List Bool} :
    Signature.IsMsg (sigParams p) m ↔ m.length = p.msgLen := by
  simp [Signature.IsMsg, HasLen, sigParams]

/-- `f` is injective on `{0,1}^n`. -/
def InjOn (n : ℕ) (f : List Bool → List Bool) : Prop :=
  ∀ x x' : List Bool, x.length = n → x'.length = n → f x = f x' → x = x'

/-- `f` maps `{0,1}^n` into `{0,1}^n`. -/
def LenPres (n : ℕ) (f : List Bool → List Bool) : Prop :=
  ∀ x : List Bool, x.length = n → (f x).length = n

theorem iterate_len {n : ℕ} {f : List Bool → List Bool} (hfl : LenPres n f) :
    ∀ (j : ℕ) (x : List Bool), x.length = n → (f^[j] x).length = n
  | 0, _, hx => hx
  | j + 1, x, hx => by
    rw [Function.iterate_succ_apply']
    exact hfl _ (iterate_len hfl j x hx)

theorem iterate_inj {n : ℕ} {f : List Bool → List Bool} (hfl : LenPres n f) (hinj : InjOn n f) :
    ∀ (j : ℕ) (x x' : List Bool), x.length = n → x'.length = n → f^[j] x = f^[j] x' → x = x'
  | 0, _, _, _, _, h => h
  | j + 1, x, x', hx, hx', h => by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply] at h
    exact hinj x x' hx hx' (iterate_inj hfl hinj j _ _ (hfl x hx) (hfl x' hx') h)

/-- The iterates of a one-way implementation computing a length-preserving `f`. -/
theorem iter_eq (q : IterOneWay.Params) (g : Impl IterOneWay.sig) (f : List Bool → List Bool)
    (hf : Lamport.Computes q g f) (hfl : LenPres q.len f) :
    ∀ (j : ℕ) (x : List Bool), x.length = q.len → IterOneWay.iter q g j x = PMF.pure (f^[j] x)
  | 0, _, _ => rfl
  | j + 1, x, hx => by
    rw [IterOneWay.iter, iter_eq q g f hf hfl j x hx, PMF.pure_bind,
      hf _ (iterate_len hfl j x hx), Function.iterate_succ_apply']

/-! ### The scheme as functions -/

/-- The signature values `f^{(sᵢ)}(xᵢ)`, `i < |s|`. -/
def sigVals (f : List Bool → List Bool) (xs : List (List Bool)) (s : List ℕ) :
    List (List Bool) :=
  (List.range s.length).map fun i => f^[s.getD i 0] (xs.getD i [])

/-- `V`'s test: `σ` encodes `N` words of `n` bits, the `i`-th with `f^{(d − sᵢ)}(σᵢ) = yᵢ`. -/
def Accepts (p : Params) (f : List Bool → List Bool) (P : List Bool → List ℕ)
    (ys : List (List Bool)) (m σ : List Bool) : Prop :=
  ∃ ss : List (List Bool), decodeArgs p.chains σ = some ss ∧
    ∀ i < p.chains, (ss.getD i []).length = p.len ∧
      f^[p.iters - (P m).getD i 0] (ss.getD i []) = ys.getD i []

open Classical in
/-- `V`'s output word: `[true]` (accept) or `[false]`. -/
noncomputable def verifyOut (p : Params) (f : List Bool → List Bool) (P : List Bool → List ℕ)
    (ys : List (List Bool)) (m σ : List Bool) : List Bool :=
  if Accepts p f P ys m σ then [true] else [false]

/-- **The laws of the Winternitz scheme at the honest keys**: `G` outputs
`(⟨xs.map f^{(d)}⟩, ⟨xs⟩)` for uniform `xs`; on every key of `N` words of `n` bits,
`S(⟨xs⟩, m) = ⟨sigVals f xs (P m)⟩` and `V(⟨xs.map f^{(d)}⟩, m, σ)` is `verifyOut`. -/
def IsWinternitzN (p : Params) (P : List Bool → List ℕ) (f : List Bool → List Bool)
    (impl : Impl Signature.sig) : Prop :=
  Signature.keyGen (sigParams p) impl =
      (Lamport.uniformWords p.len p.chains).map
        (fun xs => (encodeTuple (xs.map f^[p.iters]), encodeTuple xs)) ∧
    (∀ xs : List (List Bool), xs.length = p.chains → (∀ x ∈ xs, x.length = p.len) →
      ∀ m : List Bool, m.length = p.msgLen →
        Signature.sign (sigParams p) impl (encodeTuple xs) m =
          PMF.pure (encodeTuple (sigVals f xs (P m)))) ∧
    (∀ xs : List (List Bool), xs.length = p.chains → (∀ x ∈ xs, x.length = p.len) →
      ∀ m σ : List Bool, m.length = p.msgLen →
        Signature.verify (sigParams p) impl (encodeTuple (xs.map f^[p.iters])) m σ =
          PMF.pure (verifyOut p f P (xs.map f^[p.iters]) m σ))

/-! ### The signing oracles and the reduction -/

/-- The signing challenger's log. -/
abbrev Log := List (List Bool × List Bool)

/-- The one-time signing challenger answering a message `m` with `ans m`. -/
noncomputable def oracleWith (p : Params) (ans : List Bool → List Bool) :
    Fin 1 × List Bool → StateT Log PMF (List Bool) := fun q log =>
  if Signature.IsMsg (sigParams p) q.2 ∧
      (some 1 : Option ℕ).all (fun n => decide (log.length < n)) = true then
    PMF.pure (ans q.2, log ++ [(q.2, ans q.2)])
  else PMF.pure ([], log)

/-- The real answer: `S(xs, m)`. -/
def realAns (f : List Bool → List Bool) (P : List Bool → List ℕ) (xs : List (List Bool))
    (m : List Bool) : List Bool :=
  encodeTuple (sigVals f xs (P m))

/-- The chain `⌊j/d⌋` of the position `j`. -/
def chainOf (p : Params) (j : ℕ) : ℕ := j / p.iters

/-- The level `(j mod d) + 1 ∈ {1, …, d}` of the position `j`. -/
def levelOf (p : Params) (j : ℕ) : ℕ := j % p.iters + 1

/-- Signing `m` needs chain `⌊j/d⌋` below the level of `j`. -/
def Needs (p : Params) (P : List Bool → List ℕ) (j : ℕ) (m : List Bool) : Prop :=
  (P m).getD (chainOf p j) 0 < levelOf p j

/-- The simulated signature values: chain `a` from the challenge `y` at level `L`. -/
def simVals (p : Params) (f : List Bool → List Bool) (P : List Bool → List ℕ) (j : ℕ)
    (xs : List (List Bool)) (y m : List Bool) : List (List Bool) :=
  (List.range (P m).length).map fun i =>
    if i = chainOf p j then f^[(P m).getD i 0 - levelOf p j] y
    else f^[(P m).getD i 0] (xs.getD i [])

open Classical in
/-- `B`'s answer to a signing query with the position `j` and the challenge `y`. -/
noncomputable def simAns (p : Params) (f : List Bool → List Bool) (P : List Bool → List ℕ)
    (j : ℕ) (xs : List (List Bool)) (y m : List Bool) : List Bool :=
  if Needs p P j m then [] else encodeTuple (simVals p f P j xs y m)

/-- The adversary's input: the parameters and the public key `⟨ys⟩`. -/
def advInput (p : Params) (ys : List (List Bool)) : List Bool :=
  encodeTuple [Signature.paramsWord (sigParams p), encodeTuple ys]

/-- `A` against the real one-time signing challenger with the keys `xs`. -/
noncomputable def realRun (p : Params) (f : List Bool → List Bool) (P : List Bool → List ℕ)
    (xs : List (List Bool)) (A : Machine 1) : PMF (List Bool × Log) :=
  A.runWith (oracleWith p (realAns f P xs)) (advInput p (xs.map f^[p.iters])) []

/-- `B`'s public key: chain `a` topped by `f^{(d − L)}(y)`. -/
def simPk (p : Params) (f : List Bool → List Bool) (j : ℕ) (xs : List (List Bool))
    (y : List Bool) : List (List Bool) :=
  (xs.map f^[p.iters]).set (chainOf p j) (f^[p.iters - levelOf p j] y)

/-- `A` in `B`'s simulation. -/
noncomputable def simRun (p : Params) (f : List Bool → List Bool) (P : List Bool → List ℕ)
    (j : ℕ) (xs : List (List Bool)) (y : List Bool) (A : Machine 1) : PMF (List Bool × Log) :=
  A.runWith (oracleWith p (simAns p f P j xs y)) (advInput p (simPk p f j xs y)) []

/-- `A`'s output is canonical: `⟨m, ⟨σ₀, …, σ_{N−1}⟩⟩` with `|m| = v`, `|σᵢ| = n`. -/
def Canon (p : Params) (o : List Bool) : Prop :=
  ∃ m : List Bool, ∃ ss : List (List Bool), o = encodeTuple [m, encodeTuple ss] ∧
    m.length = p.msgLen ∧ ss.length = p.chains ∧ ∀ s ∈ ss, s.length = p.len

open Classical in
/-- `B`'s output from `A`'s output word: entry `⌊j/d⌋` of the forged signature if the output is
canonical, the empty word otherwise. -/
noncomputable def post (p : Params) (j : ℕ) (out : List Bool) : List Bool :=
  if Canon p out then
    match decodeArgs 2 out with
    | some [_, σ] =>
      match decodeArgs p.chains σ with
      | some ss => ss.getD (chainOf p j) []
      | none => []
    | _ => []
  else []

/-- `B`'s run for the position `j`: keys `xs`, the challenger's `x`, `y = f^{(L)}(x)`. -/
noncomputable def redJ (p : Params) (f : List Bool → List Bool) (P : List Bool → List ℕ)
    (A : Machine 1) (j : ℕ) : PMF (List Bool × Option (List Bool)) :=
  (Lamport.uniformWords p.len p.chains).bind fun xs => (uniformWord p.len).bind fun x =>
    (simRun p f P j xs (f^[levelOf p j] x) A).map fun r =>
      (post p j r.1, some (f^[levelOf p j] x))

/-- **The law of the reduction** `B` of Theorem 14.4 with the position law `ρ`. -/
def ReductionLaw (p : Params) (q : IterOneWay.Params) (g : Impl IterOneWay.sig)
    (f : List Bool → List Bool) (P : List Bool → List ℕ) (ρ : PMF ℕ) (A B : Machine 1) : Prop :=
  B.runWith (IterOneWay.iowOracle q g) (IterOneWay.paramsWord q) none = ρ.bind (redJ p f P A)

/-! ### Positions -/

theorem chainOf_mk (p : Params) {a ℓ : ℕ} (hℓ : ℓ < p.iters) :
    chainOf p (a * p.iters + ℓ) = a := by
  unfold chainOf
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hℓ, zero_add]

theorem levelOf_mk (p : Params) {a ℓ : ℕ} (hℓ : ℓ < p.iters) :
    levelOf p (a * p.iters + ℓ) = ℓ + 1 := by
  have h : (a * p.iters + ℓ) % p.iters = ℓ := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hℓ]
  unfold levelOf
  rw [h]

theorem pos_lt (p : Params) {a ℓ : ℕ} (ha : a < p.chains) (hℓ : ℓ < p.iters) :
    a * p.iters + ℓ < p.chains * p.iters := by
  have : (a + 1) * p.iters ≤ p.chains * p.iters := Nat.mul_le_mul_right _ ha
  rw [Nat.add_mul, one_mul] at this
  omega

theorem chainOf_lt (p : Params) {j : ℕ} (hj : j < p.chains * p.iters) : chainOf p j < p.chains :=
  Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hj)

theorem levelOf_le (p : Params) {j : ℕ} (hj : j < p.chains * p.iters) : levelOf p j ≤ p.iters := by
  have hd : 0 < p.iters := Nat.pos_of_ne_zero fun h => by simp [h] at hj
  have := Nat.mod_lt j hd
  unfold levelOf; omega

/-! ### Basic facts -/

theorem getD_map_of_lt {xs : List (List Bool)} {j : ℕ} (f : List Bool → List Bool)
    (h : j < xs.length) : (xs.map f).getD j [] = f (xs.getD j []) :=
  Lamport.getD_map_of_lt f h

theorem length_sigVals (f : List Bool → List Bool) (xs : List (List Bool)) (s : List ℕ) :
    (sigVals f xs s).length = s.length := by simp [sigVals]

theorem getD_sigVals (f : List Bool → List Bool) (xs : List (List Bool)) {s : List ℕ} {i : ℕ}
    (hi : i < s.length) : (sigVals f xs s).getD i [] = f^[s.getD i 0] (xs.getD i []) := by
  unfold sigVals
  rw [List.getD_eq_getElem _ _ (by simpa using hi)]
  simp

/-- **Correctness** of every implementation with the Winternitz laws. -/
theorem correct_of_isWinternitzN (p : Params) (P : List Bool → List ℕ)
    (f : List Bool → List Bool) (impl : Impl Signature.sig)
    (hR : IntoRange p.msgLen p.iters p.chains P) (hfl : LenPres p.len f)
    (hL : IsWinternitzN p P f impl) : Signature.Correct (sigParams p) impl := by
  intro keys hkeys m hm
  rw [hL.1, PMF.support_map] at hkeys
  obtain ⟨xs, hxs, rfl⟩ := hkeys
  obtain ⟨hlen, hwords⟩ := Lamport.mem_support_uniformWords hxs
  have hm' : m.length = p.msgLen := isMsg_sigParams.1 hm
  obtain ⟨hPl, hPd⟩ := hR m hm'
  unfold Signature.verifyLaw
  rw [hL.2.1 xs hlen hwords m hm', PMF.pure_bind, hL.2.2 xs hlen hwords m _ hm']
  have hacc : Accepts p f P (xs.map f^[p.iters]) m (encodeTuple (sigVals f xs (P m))) := by
    refine ⟨sigVals f xs (P m), ?_, ?_⟩
    · have := Lamport.decodeArgs_encodeTuple (sigVals f xs (P m))
      rwa [length_sigVals, hPl] at this
    · intro i hi
      have hxi : i < xs.length := hlen ▸ hi
      have hw : (xs.getD i []).length = p.len := by
        rw [List.getD_eq_getElem _ _ hxi]; exact hwords _ (List.getElem_mem hxi)
      rw [getD_sigVals f xs (hPl ▸ hi), getD_map_of_lt _ hxi]
      refine ⟨iterate_len hfl _ _ hw, ?_⟩
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel (hPd i hi)]
  simp [verifyOut, hacc]

/-! ### Events of the proof -/

/-- The log contains a query that needs the position `j`. -/
def Bad (p : Params) (P : List Bool → List ℕ) (j : ℕ) (log : Log) : Prop :=
  ∃ e ∈ log, Needs p P j e.1

/-- The invariant of the one-time signing challenger. -/
def Inv (p : Params) (log : Log) : Prop := log.length ≤ 1 ∧ ∀ e ∈ log, e.1.length = p.msgLen

/-- `A`'s run wins Attack Game 13.1 against the keys `xs`. -/
def WinR (p : Params) (f : List Bool → List Bool) (P : List Bool → List ℕ)
    (xs : List (List Bool)) (r : List Bool × Log) : Prop :=
  ∃ m σ : List Bool, decodeArgs 2 r.1 = some [m, σ] ∧ m.length = p.msgLen ∧
    Accepts p f P (xs.map f^[p.iters]) m σ ∧ m ∉ r.2.map Prod.fst

/-- `A`'s run wins at the position `j`: a valid forgery at level `L − 1` on chain `a`, and no
logged query needs `j`. -/
def GoodR (p : Params) (f : List Bool → List Bool) (P : List Bool → List ℕ)
    (xs : List (List Bool)) (j : ℕ) (r : List Bool × Log) : Prop :=
  ∃ m σ : List Bool, decodeArgs 2 r.1 = some [m, σ] ∧ m.length = p.msgLen ∧
    Accepts p f P (xs.map f^[p.iters]) m σ ∧ (P m).getD (chainOf p j) 0 + 1 = levelOf p j ∧
    ¬Bad p P j r.2

/-- `B`'s output from `A`'s run with the position `j` is an `n`-bit preimage of `y`. -/
def OWWin (p : Params) (f : List Bool → List Bool) (y : List Bool) (j : ℕ)
    (r : List Bool × Log) : Prop :=
  (post p j r.1).length = p.len ∧ f (post p j r.1) = y

/-- `B`'s output with the challenger's state is a win of Attack Game 14.1. -/
def OwOk (p : Params) (f : List Bool → List Bool) (z : List Bool × Option (List Bool)) : Prop :=
  ∃ y, z.2 = some y ∧ z.1.length = p.len ∧ f z.1 = y

/-- Domination freeness gives a chain where `m` is strictly below another message `m₀`. -/
theorem exists_lt_of_df (p : Params) (P : List Bool → List ℕ)
    (hR : IntoRange p.msgLen p.iters p.chains P) (hDF : DominationFree p.msgLen P)
    {m₀ m : List Bool} (h₀ : m₀.length = p.msgLen) (hm : m.length = p.msgLen) (hne : m₀ ≠ m) :
    ∃ a < p.chains, (P m).getD a 0 < (P m₀).getD a 0 ∧ (P m₀).getD a 0 ≤ p.iters := by
  have hd := hDF m₀ m h₀ hm hne
  obtain ⟨h0l, h0d⟩ := hR m₀ h₀
  obtain ⟨hml, -⟩ := hR m hm
  unfold Dominates at hd
  push Not at hd
  obtain ⟨a, ha, hlt⟩ := hd (h0l.trans hml.symm)
  rw [h0l] at ha
  exact ⟨a, ha, hlt, h0d a ha⟩

/-- **A win has a good position** (domination freeness). -/
theorem win_imp_good (p : Params) (f : List Bool → List Bool) (P : List Bool → List ℕ)
    (hR : IntoRange p.msgLen p.iters p.chains P) (hDF : DominationFree p.msgLen P)
    (xs : List (List Bool)) (hv : 1 ≤ p.msgLen) (r : List Bool × Log) (hinv : Inv p r.2)
    (h : WinR p f P xs r) : ∃ j < p.chains * p.iters, GoodR p f P xs j r := by
  obtain ⟨m, σ, hd, hm, hacc, hnot⟩ := h
  -- a message `m₀ ≠ m` above which `m` is somewhere strictly below
  obtain ⟨m₀, h₀, hne, hlog⟩ : ∃ m₀ : List Bool, m₀.length = p.msgLen ∧ m₀ ≠ m ∧
      ∀ e ∈ r.2, e.1 = m₀ := by
    obtain ⟨hlen, hall⟩ := hinv
    match hr : r.2, hlen, hall, hnot with
    | [], _, _, _ =>
      match m, hm with
      | b :: t, hm' => exact ⟨(!b) :: t, by simpa using hm', by simp, by simp⟩
      | [], hm' => exact absurd hm' (by simp; omega)
    | [e], _, hall, hnot =>
      exact ⟨e.1, hall e (by simp), fun h => hnot (by simp [h]), by simp⟩
    | _ :: _ :: _, hlen, _, _ => simp at hlen
  obtain ⟨a, ha, hlt, hle⟩ := exists_lt_of_df p P hR hDF h₀ hm hne
  have hℓ : (P m).getD a 0 < p.iters := lt_of_lt_of_le hlt hle
  refine ⟨a * p.iters + (P m).getD a 0, pos_lt p ha hℓ, m, σ, hd, hm, hacc, ?_, ?_⟩
  · rw [chainOf_mk p hℓ, levelOf_mk p hℓ]
  · rintro ⟨e, he, hn⟩
    unfold Needs at hn
    rw [chainOf_mk p hℓ, levelOf_mk p hℓ, hlog e he] at hn
    omega

theorem canon_of_accepts (p : Params) (f : List Bool → List Bool) (P : List Bool → List ℕ)
    (ys : List (List Bool)) {o m σ : List Bool} (hd : decodeArgs 2 o = some [m, σ])
    (hm : m.length = p.msgLen) (hacc : Accepts p f P ys m σ) : Canon p o := by
  obtain ⟨ss, hss, hall⟩ := hacc
  have hsl := Lamport.decodeArgs_length hss
  refine ⟨m, ss, ?_, hm, hsl, fun s hs => ?_⟩
  · rw [← Lamport.decodeArgs_spec hd, ← Lamport.decodeArgs_spec hss]
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
    have := (hall i (hsl ▸ hi)).1
    rwa [List.getD_eq_getElem _ _ hi] at this

/-- **A good position makes `B`'s output a preimage of `f^{(L)}(xₐ)`** (injectivity). -/
theorem good_imp_owWin (p : Params) (f : List Bool → List Bool) (P : List Bool → List ℕ)
    (hfl : LenPres p.len f) (hinj : InjOn p.len f) (xs : List (List Bool))
    (hlen : xs.length = p.chains) (hw : ∀ x ∈ xs, x.length = p.len) (j : ℕ)
    (hj : j < p.chains * p.iters) (r : List Bool × Log) (h : GoodR p f P xs j r) :
    OWWin p f (f^[levelOf p j] (xs.getD (chainOf p j) [])) j r := by
  obtain ⟨m, σ, hd, hm, hacc, hlev, -⟩ := h
  have hcan := canon_of_accepts p f P _ hd hm hacc
  obtain ⟨ss, hss, hall⟩ := hacc
  have ha := chainOf_lt p hj
  have hL := levelOf_le p hj
  set a := chainOf p j
  have hpost : post p j r.1 = ss.getD a [] := by
    unfold post
    rw [if_pos hcan, hd]
    simp only
    rw [hss]
  have hxa : a < xs.length := hlen ▸ ha
  have hwa : (xs.getD a []).length = p.len := by
    rw [List.getD_eq_getElem _ _ hxa]; exact hw _ (List.getElem_mem hxa)
  obtain ⟨h1, h2⟩ := hall a ha
  set ℓ := (P m).getD a 0
  rw [getD_map_of_lt _ hxa] at h2
  -- `f^{(d−ℓ)}(σₐ) = f^{(d−ℓ)}(f^{(ℓ)}(xₐ))`
  have h3 : f^[p.iters - ℓ] (ss.getD a []) = f^[p.iters - ℓ] (f^[ℓ] (xs.getD a [])) := by
    rw [h2, ← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)]
  have h4 := iterate_inj hfl hinj _ _ _ h1 (iterate_len hfl _ _ hwa) h3
  unfold OWWin
  rw [hpost, h4, ← hlev, Function.iterate_succ_apply']
  exact ⟨iterate_len hfl _ _ hwa, rfl⟩

/-! ### The signing oracles -/

theorem inv_step (p : Params) (ans : List Bool → List Bool) :
    ∀ (q : Fin 1 × List Bool) (s : Log), Inv p s →
      ∀ a s', (a, s') ∈ (oracleWith p ans q s).support → Inv p s' := by
  intro q s hs a s' h
  unfold oracleWith at h
  split_ifs at h with hc
  · simp only [PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    have h0 : s.length = 0 := by simpa using hc.2
    have hs0 : s = [] := List.eq_nil_of_length_eq_zero h0
    subst hs0
    exact ⟨by simp, by simpa using isMsg_sigParams.1 hc.1⟩
  · simp only [PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact hs

/-- Without a need of the position, the simulated answer is the real one. -/
theorem simAns_eq_realAns (p : Params) (f : List Bool → List Bool) (P : List Bool → List ℕ)
    (j : ℕ) (xs : List (List Bool)) (m : List Bool) (hn : ¬Needs p P j m) :
    simAns p f P j xs (f^[levelOf p j] (xs.getD (chainOf p j) [])) m = realAns f P xs m := by
  unfold simAns realAns
  rw [if_neg hn]
  congr 1
  unfold simVals sigVals
  refine List.map_congr_left fun i _ => ?_
  split_ifs with hi
  · subst hi
    unfold Needs at hn
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)]
  · rfl

/-- **Identical until bad**: the real and the simulated signing oracles agree until a query needs
the position `j`. -/
theorem identicalUntilBad (p : Params) (f : List Bool → List Bool) (P : List Bool → List ℕ)
    (j : ℕ) (xs : List (List Bool)) :
    ProbOracleComp.IdenticalUntilBad (spec := fun _ : Fin 1 × List Bool => List Bool)
      (oracleWith p (realAns f P xs))
      (oracleWith p (simAns p f P j xs (f^[levelOf p j] (xs.getD (chainOf p j) []))))
      (Bad p P j) := by
  apply OracleComp.IdenticalUntilBad.probOracleComp
  set y := f^[levelOf p j] (xs.getD (chainOf p j) [])
  refine ⟨?_, ?_, ?_⟩
  · intro q s _ a s' hs'
    show oracleWith p (realAns f P xs) q s (a, s') = oracleWith p (simAns p f P j xs y) q s (a, s')
    unfold oracleWith
    split_ifs with hc
    · by_cases hn : Needs p P j q.2
      · have e : simAns p f P j xs y q.2 = [] := if_pos hn
        rw [e, PMF.pure_apply, PMF.pure_apply]
        have h1 : (a, s') ≠ (realAns f P xs q.2, s ++ [(q.2, realAns f P xs q.2)]) := by
          intro h
          rw [Prod.mk.injEq] at h
          exact hs' ⟨(q.2, realAns f P xs q.2), by simp [h.2], hn⟩
        have h2 : (a, s') ≠ (([] : List Bool), s ++ [(q.2, ([] : List Bool))]) := by
          intro h
          rw [Prod.mk.injEq] at h
          exact hs' ⟨(q.2, []), by simp [h.2], hn⟩
        rw [if_neg h1, if_neg h2]
      · rw [simAns_eq_realAns p f P j xs q.2 hn]
    · rfl
  · intro q s hs x hx
    change x ∈ (oracleWith p (realAns f P xs) q s).support at hx
    unfold oracleWith at hx
    obtain ⟨e, he, hn⟩ := hs
    split_ifs at hx <;> simp only [PMF.support_pure, Set.mem_singleton_iff] at hx <;> subst hx <;>
      exact ⟨e, by simp [he], hn⟩
  · intro q s hs x hx
    change x ∈ (oracleWith p (simAns p f P j xs y) q s).support at hx
    unfold oracleWith at hx
    obtain ⟨e, he, hn⟩ := hs
    split_ifs at hx <;> simp only [PMF.support_pure, Set.mem_singleton_iff] at hx <;> subst hx <;>
      exact ⟨e, by simp [he], hn⟩

/-- The simulation does not read the base of chain `a`. -/
theorem simAns_set (p : Params) (f : List Bool → List Bool) (P : List Bool → List ℕ) (j : ℕ)
    (xs : List (List Bool)) (x y : List Bool) :
    simAns p f P j (xs.set (chainOf p j) x) y = simAns p f P j xs y := by
  funext m
  unfold simAns simVals
  split_ifs
  · rfl
  · congr 1
    refine List.map_congr_left fun i _ => ?_
    split_ifs with hi
    · rfl
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
      rw [if_neg (Ne.symm hi)]

/-! ### Probabilities -/

/-- **The real game**: `SIGadv[A]` is at most the probability that `A` wins against uniform keys
and the real one-time signing oracle. -/
theorem forge_le (p : Params) (P : List Bool → List ℕ) (f : List Bool → List Bool)
    (impl : Impl Signature.sig) (hL : IsWinternitzN p P f impl) (A : Machine 1) :
    (Signature.forgeExp (sigParams p) impl (some 1) A).toOuterMeasure
        {o | Signature.Wins (sigParams p) o} ≤
      ∑' xs, Lamport.uniformWords p.len p.chains xs *
        (realRun p f P xs A).toOuterMeasure {r | WinR p f P xs r} := by
  unfold Signature.forgeExp
  rw [hL.1, PMF.bind_map, PMF.toOuterMeasure_bind_apply]
  refine tsum_le_tsum fun xs => ?_
  by_cases hxs : xs ∈ (Lamport.uniformWords p.len p.chains).support
  · obtain ⟨hlen, hwords⟩ := Lamport.mem_support_uniformWords hxs
    have hO : Signature.signOracle (sigParams p) impl (some 1) (encodeTuple xs) =
        oracleWith p (realAns f P xs) := by
      funext q log
      unfold Signature.signOracle oracleWith
      split_ifs with hc
      · rw [hL.2.1 xs hlen hwords q.2 (isMsg_sigParams.1 hc.1), PMF.pure_map]
        rfl
      · rfl
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    simp only [Function.comp_apply]
    rw [hO]
    refine Lamport.toOuterMeasure_bind_le _ _ _ _ fun r _ o ho hw => ?_
    split at ho
    · rename_i m σ hd
      rw [PMF.support_map] at ho
      obtain ⟨w, hw', rfl⟩ := ho
      simp only [Signature.Wins] at hw
      obtain ⟨hm, hwt, hnot⟩ := hw
      have hm' := isMsg_sigParams.1 hm
      rw [hL.2.2 xs hlen hwords m σ hm', PMF.support_pure, Set.mem_singleton_iff] at hw'
      subst hw'
      refine ⟨m, σ, hd, hm', ?_, hnot⟩
      by_contra hna
      simp [verifyOut, hna] at hwt
    · simp only [PMF.support_pure, Set.mem_singleton_iff] at ho
      subst ho
      simp [Signature.Wins] at hw
  · rw [(PMF.apply_eq_zero_iff _ xs).2 hxs, zero_mul, zero_mul]

/-- **Union bound over the positions.** -/
theorem real_win_le (p : Params) (f : List Bool → List Bool) (P : List Bool → List ℕ)
    (hR : IntoRange p.msgLen p.iters p.chains P) (hDF : DominationFree p.msgLen P)
    (xs : List (List Bool)) (hv : 1 ≤ p.msgLen) (A : Machine 1) :
    (realRun p f P xs A).toOuterMeasure {r | WinR p f P xs r} ≤
      ∑ j ∈ Finset.range (p.chains * p.iters),
        (realRun p f P xs A).toOuterMeasure {r | GoodR p f P xs j r} := by
  simp only [PMF.toOuterMeasure_apply]
  rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  refine tsum_le_tsum fun r => ?_
  by_cases hw : r ∈ {r | WinR p f P xs r}
  · by_cases hr : r ∈ (realRun p f P xs A).support
    · have hinv : Inv p r.2 :=
        ProbOracleComp.runWith_invariant _ (Inv p) (inv_step p _) _ [] ⟨by simp, by simp⟩
          r.1 r.2 hr
      obtain ⟨j, hj, hg⟩ := win_imp_good p f P hR hDF xs hv r hinv hw
      rw [Set.indicator_of_mem hw]
      refine le_trans (le_of_eq ?_) (Finset.single_le_sum
        (f := fun j => Set.indicator {r | GoodR p f P xs j r} (realRun p f P xs A) r)
        (fun _ _ => zero_le) (Finset.mem_range.2 hj))
      rw [Set.indicator_of_mem (show r ∈ {r | GoodR p f P xs j r} from hg)]
    · calc Set.indicator {r | WinR p f P xs r} (realRun p f P xs A) r ≤ realRun p f P xs A r :=
            Set.indicator_le_self _ _ _
        _ = 0 := (PMF.apply_eq_zero_iff _ _).2 hr
        _ ≤ _ := zero_le
  · rw [Set.indicator_of_notMem hw]
    exact zero_le

/-- **The simulation is perfect on good runs.** -/
theorem real_good_eq_sim (p : Params) (f : List Bool → List Bool) (P : List Bool → List ℕ)
    (xs : List (List Bool)) (j : ℕ) (hj : j < p.chains * p.iters) (hlen : xs.length = p.chains)
    (A : Machine 1) :
    (realRun p f P xs A).toOuterMeasure {r | GoodR p f P xs j r} =
      (simRun p f P j xs (f^[levelOf p j] (xs.getD (chainOf p j) [])) A).toOuterMeasure
        {r | GoodR p f P xs j r} := by
  have hxa : chainOf p j < xs.length := hlen ▸ chainOf_lt p hj
  have hin : simPk p f j xs (f^[levelOf p j] (xs.getD (chainOf p j) [])) = xs.map f^[p.iters] := by
    unfold simPk
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel (levelOf_le p hj),
      List.getD_eq_getElem _ _ hxa,
      show f^[p.iters] xs[chainOf p j] = (xs.map f^[p.iters])[chainOf p j]'(by simpa using hxa)
        from (List.getElem_map ..).symm]
    exact List.set_getElem_self _
  simp only [PMF.toOuterMeasure_apply]
  refine tsum_congr fun r => ?_
  by_cases hg : r ∈ {r | GoodR p f P xs j r}
  · rw [Set.indicator_of_mem hg, Set.indicator_of_mem hg]
    obtain ⟨_, _, _, _, _, _, hb⟩ := hg
    obtain ⟨a, s'⟩ := r
    unfold realRun simRun Machine.runWith
    rw [hin]
    exact (identicalUntilBad p f P j xs).run_apply _ _ a s' hb
  · rw [Set.indicator_of_notMem hg, Set.indicator_of_notMem hg]

/-- **`B`'s run for a position `j < N d`**, after resampling the unused base `xₐ`. -/
theorem redJ_eq (p : Params) (f : List Bool → List Bool) (P : List Bool → List ℕ) (A : Machine 1)
    (j : ℕ) (hj : j < p.chains * p.iters) :
    redJ p f P A j = (Lamport.uniformWords p.len p.chains).bind fun zs =>
      (simRun p f P j zs (f^[levelOf p j] (zs.getD (chainOf p j) [])) A).map fun r =>
        (post p j r.1, some (f^[levelOf p j] (zs.getD (chainOf p j) []))) := by
  have ha := chainOf_lt p hj
  conv_rhs => rw [← Lamport.uniformWords_resample p.len _ (chainOf p j) ha]
  rw [PMF.bind_bind]
  unfold redJ
  refine Probability.PMF.bind_congr_on_support _ _ _ fun xs hxs => ?_
  obtain ⟨hlen, -⟩ := Lamport.mem_support_uniformWords hxs
  rw [PMF.bind_map]
  congr 1
  funext x
  simp only [Function.comp_apply]
  have hjl : chainOf p j < xs.length := hlen ▸ ha
  have hget : (xs.set (chainOf p j) x).getD (chainOf p j) [] = x := by
    rw [List.getD_eq_getElem _ _ (by simpa using hjl)]
    simp
  rw [hget]
  unfold simRun simPk
  rw [simAns_set, List.map_set, List.set_set]

theorem redJ_owOk (p : Params) (f : List Bool → List Bool) (P : List Bool → List ℕ)
    (A : Machine 1) (j : ℕ) (hj : j < p.chains * p.iters) :
    (redJ p f P A j).toOuterMeasure {z | OwOk p f z} =
      ∑' zs, Lamport.uniformWords p.len p.chains zs *
        (simRun p f P j zs (f^[levelOf p j] (zs.getD (chainOf p j) [])) A).toOuterMeasure
          {r | OWWin p f (f^[levelOf p j] (zs.getD (chainOf p j) [])) j r} := by
  rw [redJ_eq p f P A j hj, PMF.toOuterMeasure_bind_apply]
  refine tsum_congr fun zs => ?_
  rw [PMF.toOuterMeasure_map_apply]
  congr 2
  ext r
  simp only [Set.mem_preimage, Set.mem_setOf_eq, OwOk, OWWin, Option.some.injEq]
  constructor
  · rintro ⟨y, rfl, h1, h2⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨_, rfl, h1, h2⟩

/-- **`B`'s success**: `Σ_{j < N d} ρ(j) · Pr[B wins | j] ≤ iOWadv[B]`. -/
theorem sum_le_iow (p : Params) (k : ℕ) (g : Impl IterOneWay.sig) (f : List Bool → List Bool)
    (P : List Bool → List ℕ) (hf : Lamport.Computes (owParams k p) g f) (ρ : PMF ℕ)
    (A B : Machine 1) (hB : ReductionLaw p (owParams k p) g f P ρ A B) :
    ∑ j ∈ Finset.range (p.chains * p.iters),
        ρ j * (redJ p f P A j).toOuterMeasure {z | OwOk p f z} ≤
      (IterOneWay.iowExp (owParams k p) g B).toOuterMeasure {w | w = true} := by
  unfold IterOneWay.iowExp
  rw [hB, PMF.bind_bind, PMF.toOuterMeasure_bind_apply]
  refine le_trans (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
    (Lamport.le_toOuterMeasure_bind _ _ _ (OwOk p f) ?_) zero_le) (sum_le_tsum _)
  rintro ⟨w, oy⟩ _ ⟨y, hy, hw, hfy⟩ b hb
  simp only at hy hw hfy
  subst hy
  simp only at hb
  rw [if_pos (show w.length = (owParams k p).len from hw), hf w hw, PMF.pure_map,
    PMF.support_pure, Set.mem_singleton_iff] at hb
  simp [hb, hfy]

/-- **Theorem 14.4, the probability bound**: `SIGadv[A] ≤ c · iOWadv[B]` (in `ℝ≥0∞`). -/
theorem forge_le_iow (p : Params) (k : ℕ) (g : Impl IterOneWay.sig) (f : List Bool → List Bool)
    (P : List Bool → List ℕ) (impl : Impl Signature.sig) (hv : 1 ≤ p.msgLen)
    (hR : IntoRange p.msgLen p.iters p.chains P) (hDF : DominationFree p.msgLen P)
    (hf : Lamport.Computes (owParams k p) g f) (hfl : LenPres p.len f) (hinj : InjOn p.len f)
    (hL : IsWinternitzN p P f impl) (ρ : PMF ℕ) (c : ℝ) (hc : 0 ≤ c)
    (hρ : ∀ j < p.chains * p.iters, 1 ≤ c * (ρ j).toReal) (A B : Machine 1)
    (hB : ReductionLaw p (owParams k p) g f P ρ A B) :
    (Signature.forgeExp (sigParams p) impl (some 1) A).toOuterMeasure
        {o | Signature.Wins (sigParams p) o} ≤
      ENNReal.ofReal c *
        (IterOneWay.iowExp (owParams k p) g B).toOuterMeasure {w | w = true} := by
  calc _ ≤ ∑' xs, Lamport.uniformWords p.len p.chains xs *
          (realRun p f P xs A).toOuterMeasure {r | WinR p f P xs r} := forge_le p P f impl hL A
    _ ≤ ∑' xs, Lamport.uniformWords p.len p.chains xs *
          ∑ j ∈ Finset.range (p.chains * p.iters),
            (realRun p f P xs A).toOuterMeasure {r | GoodR p f P xs j r} :=
        tsum_le_tsum fun xs =>
          mul_le_mul_of_nonneg_left (real_win_le p f P hR hDF xs hv A) zero_le
    _ = ∑ j ∈ Finset.range (p.chains * p.iters), ∑' xs, Lamport.uniformWords p.len p.chains xs *
          (realRun p f P xs A).toOuterMeasure {r | GoodR p f P xs j r} := by
        simp_rw [Finset.mul_sum]
        exact Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)
    _ ≤ ∑ j ∈ Finset.range (p.chains * p.iters),
          (redJ p f P A j).toOuterMeasure {z | OwOk p f z} := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hj' := Finset.mem_range.1 hj
        rw [redJ_owOk p f P A j hj']
        refine tsum_le_tsum fun xs => ?_
        by_cases hxs : xs ∈ (Lamport.uniformWords p.len p.chains).support
        · obtain ⟨hlen, hw⟩ := Lamport.mem_support_uniformWords hxs
          refine mul_le_mul_of_nonneg_left ?_ zero_le
          rw [real_good_eq_sim p f P xs j hj' hlen A]
          exact PMF.toOuterMeasure_mono _ fun r hr =>
            good_imp_owWin p f P hfl hinj xs hlen hw j hj' r hr.1
        · rw [(PMF.apply_eq_zero_iff _ _).2 hxs, zero_mul, zero_mul]
    _ ≤ ∑ j ∈ Finset.range (p.chains * p.iters),
          ENNReal.ofReal c * (ρ j * (redJ p f P A j).toOuterMeasure {z | OwOk p f z}) := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [← mul_assoc]
        exact le_mul_of_one_le_left zero_le
          (Lamport.one_le_ofReal_mul hc (PMF.apply_ne_top _ _) (hρ j (Finset.mem_range.1 hj)))
    _ = ENNReal.ofReal c * ∑ j ∈ Finset.range (p.chains * p.iters),
          ρ j * (redJ p f P A j).toOuterMeasure {z | OwOk p f z} := by
        rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_le_iow p k g f P hf ρ A B hB) zero_le

/-- **Theorem 14.4, given the reduction** (for `f` injective on `{0,1}^n`). If `g` computes a
length-preserving `f` injective on `{0,1}^n` and is one-way on `d` iterates with `k` bits, `P` is
domination free into `I_d^N`, `ρ` gives each of the `N d` positions probability at least `1/c`,
and every adversary `A` has a reduction `B` with the reduction law and `cost B ≤ F · cost A`,
then every implementation with the laws `IsWinternitzN` is a secure one-time signature with
`λ` bits whenever `2^λ · c · F ≤ 2^k`. -/
theorem oneTimeSecure_of_reduction (p : Params) (k : ℕ) (g : Impl IterOneWay.sig)
    (f : List Bool → List Bool) (P : List Bool → List ℕ) (impl : Impl Signature.sig)
    (hv : 1 ≤ p.msgLen) (hR : IntoRange p.msgLen p.iters p.chains P)
    (hDF : DominationFree p.msgLen P) (hf : Lamport.Computes (owParams k p) g f)
    (hfl : LenPres p.len f) (hinj : InjOn p.len f) (hL : IsWinternitzN p P f impl)
    (how : IterOneWay.OneWayOnIterates (owParams k p) g) (ρ : PMF ℕ) (c : ℝ) (hc : 0 ≤ c)
    (hρ : ∀ j < p.chains * p.iters, 1 ≤ c * (ρ j).toReal) (F : ℕ)
    (hred : ∀ A : Machine 1, ∃ B : Machine 1,
      ReductionLaw p (owParams k p) g f P ρ A B ∧ B.cost ≤ F * A.cost)
    (hpar : (2 : ℝ) ^ p.secBits * (c * F) ≤ 2 ^ k) :
    Signature.QTimeSecure 1 (sigParams p) impl := by
  intro A
  obtain ⟨B, hB, hcost⟩ := hred A
  have key := forge_le_iow p k g f P impl hv hR hDF hf hfl hinj hL ρ c hc hρ A B hB
  have hne : (IterOneWay.iowExp (owParams k p) g B).toOuterMeasure {w | w = true} ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (Lamport.outer_le_one _ _)
  have hadv : prob (Signature.forgeExp (sigParams p) impl (some 1) A)
      (Signature.Wins (sigParams p)) ≤
      c * prob (IterOneWay.iowExp (owParams k p) g B) (fun w => w = true) + 0 := by
    rw [add_zero]
    unfold prob
    calc _ ≤ (ENNReal.ofReal c *
          (IterOneWay.iowExp (owParams k p) g B).toOuterMeasure {w | w = true}).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hne) key
      _ = _ := by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc]
  exact NumberKit.winBits_of_reduction hc le_rfl (Machine.one_le_cost A) hadv hcost (how B)
    (by rw [mul_zero, add_zero]; exact hpar)

/-- The two propositions of `QTimeSignature 1`. -/
theorem qTimeSignature_prop (p : Params) (impl : Impl Signature.sig)
    (hc : Signature.Correct (sigParams p) impl)
    (hs : Signature.QTimeSecure 1 (sigParams p) impl) :
    ∀ i : Fin 2, (QTimeSignature 1 (sigParams p)).prop i (sigParams p) impl := by
  intro i
  show (if i = 0 then Signature.Correct (sigParams p) impl
    else Signature.QTimeSecure 1 (sigParams p) impl)
  split_ifs
  · exact hc
  · exact hs

/-- A well-defined `g` computing `f` maps `{0,1}^n` into `{0,1}^n`. -/
theorem lenPres_of_wellDefined {k : ℕ} {p : Params} {g : Impl IterOneWay.sig}
    {f : List Bool → List Bool} (hf : Lamport.Computes (owParams k p) g f)
    (hw : IterOneWay.WellDefined (owParams k p) g) : LenPres p.len f := by
  intro x hx
  have h := hw x hx
  rw [hf x hx] at h
  by_contra hne
  unfold prob at h
  have h0 : (PMF.pure (f x)).toOuterMeasure
      {y : List Bool | y.length = (owParams k p).len} = 0 := by
    rw [PMF.toOuterMeasure_pure_apply, if_neg (by simpa [owParams] using hne)]
  rw [h0] at h
  simp at h

/-- An implementation `g` whose law is injective on `{0,1}^n` computes an injective `f`. -/
theorem injOn_of_eval {q : IterOneWay.Params} {g : Impl IterOneWay.sig}
    {f : List Bool → List Bool} (hf : Lamport.Computes q g f)
    (h : ∀ x x' : List Bool, x.length = q.len → x'.length = q.len →
      IterOneWay.eval q g x = IterOneWay.eval q g x' → x = x') : InjOn q.len f := by
  intro x x' hx hx' hfx
  exact h x x' hx hx' (by rw [hf x hx, hf x' hx', hfx])

/-- With `v ≥ 1`, a domination free `P` into `I_d^N` needs `N ≥ 1` and `d ≥ 1`. -/
theorem one_le_positions (p : Params) (P : List Bool → List ℕ) (hv : 1 ≤ p.msgLen)
    (hR : IntoRange p.msgLen p.iters p.chains P) (hDF : DominationFree p.msgLen P) :
    1 ≤ p.chains * p.iters := by
  obtain ⟨a, ha, hlt, hle⟩ := exists_lt_of_df p P hR hDF
    (m₀ := true :: List.replicate (p.msgLen - 1) false)
    (m := false :: List.replicate (p.msgLen - 1) false) (by simp; omega) (by simp; omega)
    (by simp)
  exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))

/-! ### Sanity checks -/

/-- Position `0` is chain `0` at level `1`. -/
example (p : Params) (hd : 1 ≤ p.iters) : chainOf p 0 = 0 ∧ levelOf p 0 = 1 := by
  simp [chainOf, levelOf]

/-- The empty word is never canonical. -/
example (p : Params) : ¬ Canon p [] := by
  rintro ⟨m, ss, h, -⟩
  have := congrArg List.length h
  rw [Tape.Prog.encodeTuple_cons, List.length_append, Tape.Prog.length_frame] at this
  simp only [List.length_nil] at this
  omega

end Foundations.Winternitz
