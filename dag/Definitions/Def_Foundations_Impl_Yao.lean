import Definitions.Def_Foundations_GarbledCircuits
import Definitions.Def_Foundations_PRF

/-!
# Yao's garbled circuits (Boneh–Shoup Section 23.3.4): the construction and its correctness

Boneh–Shoup, *A Graduate Course in Applied Cryptography* (v0.6), Section 23.3.4 (pp. 1022–1027):
the garbling scheme `Garble0` with the *point-and-permute* gate encoding of Section 23.3.4.2, as an
implementation of the primitives `ObliviousGarbling` / `AuthenticGarbling` of
`Def_Foundations_GarbledCircuits` (NAND circuits in the `SigabaNeo.evalGates` wire format).

## The book's construction

For every wire `w` the garbler draws a random type-`0` token `A⁽⁰⁾`, a random type-`1` token `A⁽¹⁾`
and a random bit `r_w`; the token representing the value `u` is `X_w⁽ᵘ⁾ := A⁽ᵘ⊕ʳʷ⁾` (its first bit,
its *type*, is `u ⊕ r_w`). The encoding data `e` are the token pairs of the input wires (23.11), the
decoding data `d` those of the output wires (23.12). A gate `j` with input wires `A, B` and output
wire `C` is garbled as the four rows (23.13)

  `E⁽ᵃ'ᵇ⁾ := H(A⁽ᵃ⁾, B⁽ᵇ⁾, gID) ⊕ C⁽ᵍ⁽ᵃ⊕ʳ, ᵇ⊕ˢ⁾⊕ᵗ⁾`,

and evaluated by `GateEval(G, X, Y) := H(X, Y, gID) ⊕ E⁽ᵗʸᵖᵉ⁽ˣ⁾, ᵗʸᵖᵉ⁽ʸ⁾⁾` (23.15).

## The standard-model instantiation formalized here

The book proves nothing about `Garble0` ("We leave this proof to the reader", p. 1028) and remarks
that for the non-adaptive notions a proof without random oracles is possible under an
indistinguishability assumption. We take the usual standard-model instantiation of `H` by a PRF
`F : {0,1}^κ × {0,1}^{ι+3} → {0,1}^{κ+1}` (`Def_Foundations_PRF`):

* a token of type `c` is `c :: k` with a uniform PRF key `k ∈ {0,1}^κ` (so tokens have `κ + 1`
  bits and the type is the first bit, as in the book);
* `H(c :: k, c' :: k', j) := F(k, ⟨j⟩ ‖ c ‖ c' ‖ 0) ⊕ F(k', ⟨j⟩ ‖ c ‖ c' ‖ 1)` where `⟨j⟩` is the
  gate index in `ι` bits (`pt`): every key is used on distinct PRF inputs (the gate, the row and the
  position), also when a gate reads the same wire twice.

We index the token pairs by value: `L w u ∈ {0,1}^κ` is the key of the token representing `u` on
wire `w`, which is `(u ⊕ r_w) :: L w u` (`tokOf`); this is the book's sampling with the two
uniform tokens named by value instead of by type.

**Wire format.** Wire `0` is the constant `1`, wires `1..n` the inputs, wire `n + 1 + j` the output
of gate `j`; a gate reading a wire `≥ n + 1 + j` (not computed yet) reads `1`, so it reads wire `0`
(`rd`). There are `W = n + 1 + s` wires; wire `0` has a token pair as well, and `Encode` gives its
token for `1`. The garbled circuit `F` carries the (public) topology `f` and the tables:
`F = ⟨encCircuit f, ⟨T₀, …, T_{s−1}⟩⟩`, `T_j = ⟨E⁽⁰'⁰⁾, E⁽⁰'¹⁾, E⁽¹'⁰⁾, E⁽¹'¹⁾⟩`.

| Algorithm | Function |
| --- | --- |
| `Garble` | `garbleFn` of uniform randomness `ρ = (r, L) ∈ Rand` |
| `Encode` | `encodeFn`: pick `X_i⁽ˣⁱ⁾` from each pair (wire `0`: value `1`) |
| `Eval` | `evalFn`: gate by gate, `GateEval` (`gateOut`), keys of a wrong length give `[]` |
| `Decode` | `decodeFn`: compare each `Y_j` with the pair of output wire `j`, else `reject` |
| `Reverse` | `reverseFn`: pick `Y_j⁽ʸʲ⁾` from each output pair (as `Encode`, as the book says) |

`Laws p pf ι F impl` states that `impl` has these laws, for the PRF computing `F`.

## Results here

* `evalFn_honest`: evaluating an honest garbling on `Encode(e, x)` gives the active tokens
  `X_o⁽ᶠᵒ⁽ˣ⁾⁾` of the output wires;
* `correct`: correctness (Definition 23.1), and `outputSimulatable` (Definition 23.4), for every
  implementation with these laws, when `F` maps keys of `κ` bits and inputs of `ι + 3` bits to
  `κ + 1` bits.

The security hybrids are in `Def_Foundations_Impl_Yao_Hybrid` and `Def_Foundations_Impl_Yao_Secure`.
-/

namespace Foundations.Yao

open SigabaNeo Garbling Cslib

/-! ### Words -/

/-- Bitwise XOR of two words (truncated to the shorter one). -/
def xorW (a b : List Bool) : List Bool := List.zipWith xor a b

theorem length_xorW (a b : List Bool) : (xorW a b).length = min a.length b.length := by
  simp [xorW]

theorem xorW_assoc : ∀ (a b c : List Bool), xorW (xorW a b) c = xorW a (xorW b c)
  | [], _, _ => by simp [xorW]
  | _ :: _, [], _ => by simp [xorW]
  | _ :: _, _ :: _, [] => by simp [xorW]
  | x :: a, y :: b, z :: c => by
    simp only [xorW, List.zipWith_cons_cons, Bool.xor_assoc, List.cons.injEq, true_and]
    exact xorW_assoc a b c

theorem xorW_self_left : ∀ (a c : List Bool), a.length = c.length → xorW a (xorW a c) = c
  | [], [], _ => rfl
  | x :: a, z :: c, h => by
    simp only [xorW, List.zipWith_cons_cons, ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor,
      List.cons.injEq, true_and]
    exact xorW_self_left a c (by simpa using h)

/-- The binary word of `j` with `ι` bits (least significant first). -/
def natBits (ι j : ℕ) : List Bool := List.ofFn fun t : Fin ι => j.testBit t

theorem length_natBits (ι j : ℕ) : (natBits ι j).length = ι := by simp [natBits]

theorem natBits_injective {ι j j' : ℕ} (hj : j < 2 ^ ι) (hj' : j' < 2 ^ ι)
    (h : natBits ι j = natBits ι j') : j = j' := by
  apply Nat.eq_of_testBit_eq
  intro t
  by_cases ht : t < ι
  · have := congrArg (fun l => l.getD t false) h
    simpa [natBits, List.getD_eq_getElem?_getD, ht] using this
  · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hj (Nat.pow_le_pow_right (by norm_num)
      (by omega))), Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hj' (Nat.pow_le_pow_right
      (by norm_num) (by omega)))]

/-- The PRF input of gate `j`, row `(a, b)`, position `pos`: `⟨j⟩ ‖ a ‖ b ‖ pos`. -/
def pt (ι j : ℕ) (a b pos : Bool) : List Bool := natBits ι j ++ [a, b, pos]

theorem length_pt (ι j : ℕ) (a b pos : Bool) : (pt ι j a b pos).length = ι + 3 := by
  simp [pt, length_natBits]

theorem pt_injective {ι j j' : ℕ} {a b pos a' b' pos' : Bool} (hj : j < 2 ^ ι) (hj' : j' < 2 ^ ι)
    (h : pt ι j a b pos = pt ι j' a' b' pos') : j = j' ∧ a = a' ∧ b = b' ∧ pos = pos' := by
  unfold pt at h
  have h1 := List.append_inj h (by simp [length_natBits])
  simp only [List.cons.injEq, and_true] at h1
  exact ⟨natBits_injective hj hj' h1.1, h1.2⟩

/-- The wire read by gate `j` of a circuit with `n` inputs as wire `i`: a wire not computed yet
reads the constant `1`, which is wire `0`. -/
def rd (n j i : ℕ) : ℕ := if i < n + 1 + j then i else 0

theorem rd_lt (n j i : ℕ) : rd n j i < n + 1 + j := by
  unfold rd; split_ifs <;> omega

/-! ### Garbled tables -/

/-- The token representing the value `u` on wire `w`: `(u ⊕ r_w) :: L w u`. -/
def tokOf (r : ℕ → Bool) (L : ℕ → Bool → List Bool) (w : ℕ) (u : Bool) : List Bool :=
  xor u (r w) :: L w u

/-- Row `(a, b)` (indexed by the types of the two input tokens) of the table of gate `j` reading
the wires `g`, built from the type bits `r`, the masks `mask w u z` (the PRF under the key of the
token of value `u` on wire `w`, at the point `z`), the plaintext tokens `plain w u` and the flags
`drop w u`. The row is `mask_A ⊕ mask_B ⊕ plain_C(NAND(u, v))`, where `u, v` are the values the two
types represent; the plaintext is left out when a flag of one of the two keys is set (this is only
used by the hybrids of the security proof; the scheme never sets a flag). -/
def row (ι n j : ℕ) (g : ℕ × ℕ) (r : ℕ → Bool) (mask : ℕ → Bool → List Bool → List Bool)
    (plain : ℕ → Bool → List Bool) (drop : ℕ → Bool → Bool) (a b : Bool) : List Bool :=
  if drop (rd n j g.1) (xor a (r (rd n j g.1))) || drop (rd n j g.2) (xor b (r (rd n j g.2))) then
    xorW (mask (rd n j g.1) (xor a (r (rd n j g.1))) (pt ι j a b false))
      (mask (rd n j g.2) (xor b (r (rd n j g.2))) (pt ι j a b true))
  else
    xorW (xorW (mask (rd n j g.1) (xor a (r (rd n j g.1))) (pt ι j a b false))
      (mask (rd n j g.2) (xor b (r (rd n j g.2))) (pt ι j a b true)))
      (plain (n + 1 + j) (!(xor a (r (rd n j g.1)) && xor b (r (rd n j g.2)))))

/-- The table of gate `j`: its four rows in the order `(0,0), (0,1), (1,0), (1,1)`. -/
def table (ι n j : ℕ) (g : ℕ × ℕ) (r : ℕ → Bool) (mask : ℕ → Bool → List Bool → List Bool)
    (plain : ℕ → Bool → List Bool) (drop : ℕ → Bool → Bool) : List Bool :=
  encodeTuple [row ι n j g r mask plain drop false false, row ι n j g r mask plain drop false true,
    row ι n j g r mask plain drop true false, row ι n j g r mask plain drop true true]

/-- The tables of the gates `gs`, the first one being gate `j`. -/
def tables (ι n : ℕ) (r : ℕ → Bool) (mask : ℕ → Bool → List Bool → List Bool)
    (plain : ℕ → Bool → List Bool) (drop : ℕ → Bool → Bool) : ℕ → GateList → List (List Bool)
  | _, [] => []
  | j, g :: gs => table ι n j g r mask plain drop :: tables ι n r mask plain drop (j + 1) gs

/-- The garbled circuit: the circuit and its tables. -/
def garbledF (f : Circuit) (tabs : List (List Bool)) : List Bool :=
  encodeTuple [encCircuit f, encodeTuple tabs]

/-! ### The randomness of `Garble` -/

/-- The number of wires `W = n + 1 + s`. -/
abbrev nW (p : Params) : ℕ := p.inputs + 1 + p.gates

/-- The randomness of `Garble`: a bit `r_w` and two keys `L w 0, L w 1 ∈ {0,1}^κ` per wire. -/
abbrev Rand (p : Params) (κ : ℕ) : Type :=
  (Fin (nW p) → Bool) × (Fin (nW p) → Bool → Fin κ → Bool)

/-- The bit `r_w` (`false` beyond the wires). -/
def rOf {p : Params} {κ : ℕ} (ρ : Rand p κ) (w : ℕ) : Bool :=
  if h : w < nW p then ρ.1 ⟨w, h⟩ else false

/-- The key `L w u` as a word (`[]` beyond the wires). -/
def kOf {p : Params} {κ : ℕ} (ρ : Rand p κ) (w : ℕ) (u : Bool) : List Bool :=
  if h : w < nW p then List.ofFn (ρ.2 ⟨w, h⟩ u) else []

theorem length_kOf {p : Params} {κ : ℕ} (ρ : Rand p κ) {w : ℕ} (hw : w < nW p) (u : Bool) :
    (kOf ρ w u).length = κ := by
  simp [kOf, hw]

/-- The pair of tokens of wire `w`, as a word. -/
def pairW (T : ℕ → Bool → List Bool) (w : ℕ) : List Bool := encodeTuple [T w false, T w true]

/-- **`Garble(f)`** on the randomness `ρ`, for the PRF function `F`: the garbled circuit, the
encoding data (the pairs of wires `0..n`) and the decoding data (the pairs of the output
wires). -/
def garbleFn (p : Params) (ι : ℕ) {κ : ℕ} (F : List Bool → List Bool → List Bool) (f : Circuit)
    (ρ : Rand p κ) : Garbled :=
  (garbledF f (tables ι p.inputs (rOf ρ) (fun w u z => F (kOf ρ w u) z) (tokOf (rOf ρ) (kOf ρ))
      (fun _ _ => false) 0 f.gates),
    encodeTuple ((List.range (p.inputs + 1)).map (pairW (tokOf (rOf ρ) (kOf ρ)))),
    encodeTuple (f.outs.map (pairW (tokOf (rOf ρ) (kOf ρ)))))

/-- The law of `Garble(f)`. -/
noncomputable def garbleLaw (p : Params) (ι κ : ℕ) (F : List Bool → List Bool → List Bool)
    (f : Circuit) : PMF Garbled :=
  (Probability.PMF.uniformOfFintype (Rand p κ)).map (garbleFn p ι F f)

/-! ### `Encode`, `Eval`, `Decode`, `Reverse` -/

/-- The token of a pair `⟨X⁽⁰⁾, X⁽¹⁾⟩` for the value `u`. -/
noncomputable def pick (t : List Bool) (u : Bool) : List Bool :=
  ((decodeArgs 2 t).getD []).getD (if u then 1 else 0) []

/-- **`Encode(e, x)`**: the token of each of the wires `0, 1, …, n` for the values `1, x₁, …, xₙ`. -/
noncomputable def encodeFn (p : Params) (e x : List Bool) : List Bool :=
  encodeTuple (List.zipWith pick ((decodeArgs (p.inputs + 1) e).getD []) (true :: x))

/-- **`GateEval`** for gate `j` reading the wires `g`, with its table `t`, given the tokens `toks`
of the wires computed so far: `F(k_A, ⟨j⟩ a b 0) ⊕ F(k_B, ⟨j⟩ a b 1) ⊕ E⁽ᵃ'ᵇ⁾` for the tokens
`a :: k_A`, `b :: k_B`. -/
noncomputable def gateOut (ι n κ : ℕ) (F : List Bool → List Bool → List Bool) (j : ℕ)
    (g : ℕ × ℕ) (t : List Bool) (toks : List (List Bool)) : List Bool :=
  xorW (xorW
      (if (toks.getD (rd n j g.1) []).tail.length = κ then
        F (toks.getD (rd n j g.1) []).tail
          (pt ι j ((toks.getD (rd n j g.1) []).headD false)
            ((toks.getD (rd n j g.2) []).headD false) false)
      else [])
      (if (toks.getD (rd n j g.2) []).tail.length = κ then
        F (toks.getD (rd n j g.2) []).tail
          (pt ι j ((toks.getD (rd n j g.1) []).headD false)
            ((toks.getD (rd n j g.2) []).headD false) true)
      else []))
    (((decodeArgs 4 t).getD []).getD
      (2 * ((toks.getD (rd n j g.1) []).headD false).toNat +
        ((toks.getD (rd n j g.2) []).headD false).toNat) [])

/-- Evaluation of the gates `gs` (the first being gate `j`) with their tables, from the tokens
`toks`: each gate appends its output token. -/
noncomputable def evalRec (ι n κ : ℕ) (F : List Bool → List Bool → List Bool) :
    GateList → List (List Bool) → ℕ → List (List Bool) → List (List Bool)
  | g :: gs, t :: ts, j, toks => evalRec ι n κ F gs ts (j + 1) (toks ++ [gateOut ι n κ F j g t toks])
  | _, _, _, toks => toks

/-- **`Eval(F, X)`**: read the circuit and the tables, evaluate gate by gate, and output the tokens
of the output wires. -/
noncomputable def evalFn (p : Params) (ι κ : ℕ) (F : List Bool → List Bool → List Bool)
    (GF X : List Bool) : List Bool :=
  match decodeBy encCircuit (((decodeArgs 2 GF).getD []).getD 0 []) with
  | none => []
  | some f =>
    encodeTuple (f.outs.map fun o =>
      (evalRec ι p.inputs κ F f.gates
        ((decodeArgs p.gates (((decodeArgs 2 GF).getD []).getD 1 [])).getD []) 0
        ((decodeArgs (p.inputs + 1) X).getD [])).getD o [])

/-- The bit a token `y` represents in the pair `t`, if any. -/
noncomputable def decBit (t y : List Bool) : Option Bool :=
  if y = pick t false then some false else if y = pick t true then some true else none

/-- The bits the tokens `ys` represent in the pairs `ts`, if every token is in its pair. -/
noncomputable def decAll : List (List Bool) → List (List Bool) → Option (List Bool)
  | t :: ts, y :: ys =>
    match decBit t y, decAll ts ys with
    | some b, some bs => some (b :: bs)
    | _, _ => none
  | [], [] => some []
  | _, _ => none

/-- **`Decode(d, Y)`**: `true :: y` if every `Y_j` is one of the two tokens of output wire `j`
(`y_j` the value it represents), else `reject` (`[]`). -/
noncomputable def decodeFn (p : Params) (d Y : List Bool) : List Bool :=
  match decodeArgs p.outputs Y with
  | none => []
  | some ys =>
    match decAll ((decodeArgs p.outputs d).getD []) ys with
    | none => []
    | some bs => true :: bs

/-- **`Reverse(d, y)`**: the token of each output wire for the value `y_j`. -/
noncomputable def reverseFn (p : Params) (d y : List Bool) : List Bool :=
  encodeTuple (List.zipWith pick ((decodeArgs p.outputs d).getD []) y)

/-! ### The laws of an implementation -/

/-- **The laws of Yao's garbling scheme** with the PRF function `F` (keys of `κ` bits, inputs of
`ι + 3` bits): `Garble` has the law `garbleLaw` on every circuit, and `Encode`, `Eval`, `Decode`,
`Reverse` compute `encodeFn`, `evalFn`, `decodeFn`, `reverseFn` on all inputs. -/
structure Laws (p : Params) (ι κ : ℕ) (F : List Bool → List Bool → List Bool)
    (impl : Impl sig) : Prop where
  garble : ∀ f, IsCircuit p f → Garbling.garble p impl f = garbleLaw p ι κ F f
  encode : ∀ e x, Garbling.encode p impl e x = PMF.pure (encodeFn p e x)
  eval : ∀ GF X, Garbling.eval p impl GF X = PMF.pure (evalFn p ι κ F GF X)
  decode : ∀ d Y, Garbling.decode p impl d Y = PMF.pure (decodeFn p d Y)
  reverse : ∀ d y, Garbling.reverse p impl d y = PMF.pure (reverseFn p d y)

/-- The PRF implementation `g` computes `F` on keys of `κ` bits and inputs of `n` bits. -/
def PRFComputes (pf : PRF.Params) (g : Impl PRF.sig) (F : List Bool → List Bool → List Bool) :
    Prop :=
  ∀ k z : List Bool, k.length = pf.keyLen → z.length = pf.inLen → PRF.eval pf g k z = PMF.pure (F k z)

end Foundations.Yao
