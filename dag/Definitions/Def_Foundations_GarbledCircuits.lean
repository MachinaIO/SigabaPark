import Definitions.Def_Foundations_Game
import SigabaNeoStd.Machines.Gates

/-!
# Garbling schemes: obliviousness, authenticity, output simulatability

Boneh–Shoup, *A Graduate Course in Applied Cryptography* (v0.6), Section 23.3: a garbling scheme
`(Garble, Encode, Eval, Decode)` (Definition 23.1, p. 1020–1021, with its correctness requirement,
p. 1021) and its security properties (Section 23.3.5): **obliviousness** (Attack Game 23.1 and
Definition 23.2, p. 1027), **authenticity** (Attack Game 23.2, p. 1027–1028, and Definition 23.3,
p. 1028) and **output simulatability** (Definition 23.4, p. 1028). Two primitives share the syntax
and correctness:

* `ObliviousGarbling p`: correctness, obliviousness and output simulatability (what the
  honest-but-curious 2-party protocol of Section 23.3.6 uses);
* `AuthenticGarbling p`: correctness, obliviousness, authenticity and output simulatability (with
  authenticity, as the maliciously secure protocol of Section 23.3.7 uses).

**Circuits.** The book's boolean circuits have two-input gates of any kind (Section 23.3.1). We
take NAND circuits in the wire format of `SigabaNeo.evalGates` (`SigabaNeoStd.Machines.Gates`, as
in `Def_WE_CircuitSAT`): wire `0` is the constant `1`, wires `1, …, n` are the inputs, wire
`n + 1 + j` is the output of gate `j`, and a wire not yet computed reads `1`. A circuit with `n`
inputs, `s` gates and `k` outputs (all fixed parameters) is a gate list of length `s` and a list of
`k` output wires, every wire below `n + 1 + s`; `f(x)` is the list of the values on the output
wires (`Circuit.eval`). Every two-input gate is a constant-size NAND circuit, so this loses only a
constant factor in size.

**Algorithms.**

| Algorithm | Inputs | Outputs | Randomized |
| --- | --- | --- | --- |
| `Garble` | `f` | `F`, `e`, `d` | yes |
| `Encode` | `e`, `x` | `X` | no |
| `Eval` | `F`, `X` | `Y` | no |
| `Decode` | `d`, `Y` | `y` | no |
| `Reverse` | `d`, `y` | `Y` | no |

Each receives first the parameters `(1^λ, 1^n, 1^s, 1^k)`. `f` is given as
`encodeTuple [encGates gates, encodeTuple (outs.map unary)]` (`encCircuit`), the input `x` and
output `y` as their bit lists. **Output of `Decode`:** `true :: y` is the vector `y`; every word not
starting with `true` is `reject`. `Reverse` is the "efficient deterministic algorithm" whose
existence Definition 23.4 asks for; it is part of the implementation (and of its cost), which is
how "there is an efficient algorithm" becomes concrete.

**Propositions.**

1. `Correct` (p. 1021): for every circuit `f`, every output `(F, e, d)` of `Garble(f)` and every
   `x ∈ {0,1}^n`, `Decode(d, Eval(F, Encode(e, x))) = f(x)`.
2. `Oblivious` with `λ` bits (Attack Game 23.1): `A : Machine 1` sends `(f, x⁽⁰⁾, x⁽¹⁾)`; the
   challenger answers `(F, X)` with `(F, e, d) ← Garble(f)` and `X ← Encode(e, x⁽ᵇ⁾)`.
   `2^λ · advantage² ≤ cost A`. (There is no condition `f(x⁽⁰⁾) = f(x⁽¹⁾)`: `d` stays hidden.)
3. `Authentic` with `λ` bits (Attack Game 23.2): `A : Machine 1` sends `(f, x)`, is answered
   `(F, X)` as above, and outputs `Ŷ`; it wins if `Ŷ ≠ Eval(F, X)` and `Decode(d, Ŷ) ≠ reject`.
   `2^λ · Pr[A wins] ≤ cost A`.
4. `OutputSimulatable` (Definition 23.4): for every circuit `f`, every output `(F, e, d)` of
   `Garble(f)` and every `x`, `Eval(F, Encode(e, x)) = Reverse(d, f(x))`.

**Modelling choices.**

* The circuit and input are the adversary's single query (non-adaptive notions, as in the
  attack games); later and malformed queries (a word that is no valid circuit, inputs not in
  `{0,1}^n`) are answered with the empty word. An adversary of Attack Game 23.2 that sends no
  well-formed query loses.
* The adaptive notions sketched after Definition 23.4 (inputs chosen after seeing `F`) are not
  formalized.

**Cost.** The steps of one run each of the five algorithms at their worst case, plus the
description length of each machine.
-/

namespace Foundations

open SigabaNeo

namespace Garbling

/-- The parameters: `λ`, and the shape `(n, s, k)` of the circuits. -/
structure Params where
  /-- `λ`: the bits of security. -/
  secBits : ℕ
  /-- `n`: the number of input bits. -/
  inputs : ℕ
  /-- `s`: the number of NAND gates. -/
  gates : ℕ
  /-- `k`: the number of output bits. -/
  outputs : ℕ

/-- A NAND circuit: its gates in the format of `SigabaNeo.evalGates` and its output wires. -/
structure Circuit where
  /-- The gates: the two wires each NAND gate reads. -/
  gates : GateList
  /-- The output wires. -/
  outs : List ℕ

/-- The values of all wires of the circuit on the input `x`: `1`, then `x`, then the gate
outputs. -/
def Circuit.wires (f : Circuit) (x : List Bool) : List Bool :=
  (f.gates.foldl estep (true :: x, true)).1

/-- `f(x)`: the values on the output wires. -/
def Circuit.eval (f : Circuit) (x : List Bool) : List Bool :=
  f.outs.map fun i => (f.wires x).getD i true

/-- `f` is a circuit of the shape `(n, s, k)`: `s` gates and `k` output wires, every wire below
`n + 1 + s`. -/
def IsCircuit (p : Params) (f : Circuit) : Prop :=
  f.gates.length = p.gates ∧ (∀ g ∈ f.gates, g.1 < p.inputs + 1 + p.gates ∧
    g.2 < p.inputs + 1 + p.gates) ∧ f.outs.length = p.outputs ∧
    ∀ o ∈ f.outs, o < p.inputs + 1 + p.gates

/-- `x` is an input: it has `n` bits. -/
def IsInput (p : Params) (x : List Bool) : Prop := x.length = p.inputs

theorem unary_injective : Function.Injective unary := fun a b h => by
  simpa [unary] using congrArg List.length h

/-- The encoding of a circuit: `encodeTuple [encGates gates, encodeTuple (outs.map unary)]`. -/
def encCircuit : Circuit ↪ List Bool :=
  ⟨fun f => encodeTuple [encGates f.gates, encodeTuple (f.outs.map unary)], fun f g h => by
    have h1 := encodeTuple_injective h
    simp only [List.cons.injEq, and_true] at h1
    have hg := encGates.injective h1.1
    have ho := (List.map_injective_iff.mpr unary_injective) (encodeTuple_injective h1.2)
    cases f
    cases g
    simp_all⟩

/-- The algorithms: `Garble` (`0`), `Encode` (`1`), `Eval` (`2`), `Decode` (`3`), `Reverse`
(`4`). -/
abbrev Alg := Fin 5

/-- `Garble`, the algorithm `0`. -/
def Alg.garble : Alg := 0

/-- `Encode`, the algorithm `1`. -/
def Alg.encode : Alg := 1

/-- `Eval`, the algorithm `2`. -/
def Alg.eval : Alg := 2

/-- `Decode`, the algorithm `3`. -/
def Alg.decode : Alg := 3

/-- `Reverse`, the algorithm `4`. -/
def Alg.reverse : Alg := 4

/-- The signatures of the algorithms. -/
def sig (a : Alg) : AlgSig :=
  if a = Alg.garble then
    { name := "Garble", inputs := ["f"], outputs := ["F", "e", "d"], randomized := true }
  else if a = Alg.encode then
    { name := "Encode", inputs := ["e", "x"], outputs := ["X"], randomized := false }
  else if a = Alg.eval then
    { name := "Eval", inputs := ["F", "X"], outputs := ["Y"], randomized := false }
  else if a = Alg.decode then
    { name := "Decode", inputs := ["d", "Y"], outputs := ["y"], randomized := false }
  else
    { name := "Reverse", inputs := ["d", "y"], outputs := ["Y"], randomized := false }

/-- The encoded parameters given to every algorithm: `(1^λ, 1^n, 1^s, 1^k)`. -/
def paramsWord (p : Params) : List Bool :=
  encodeTuple [unary p.secBits, unary p.inputs, unary p.gates, unary p.outputs]

/-- An output word of `Decode` is `reject`: it does not start with `true`. -/
def IsReject (w : List Bool) : Prop := w.head? ≠ some true

/-- The garbled circuit and its encoding data: `(F, e, d)`. -/
abbrev Garbled := List Bool × List Bool × List Bool

section Algorithms

variable (p : Params) (impl : Impl sig)

/-- `Garble(f)`: the law of `(F, e, d)`. -/
noncomputable def garble (f : Circuit) : PMF Garbled :=
  (impl.run Alg.garble (paramsWord p) [encCircuit f]).map fun out =>
    (out.getD 0 [], out.getD 1 [], out.getD 2 [])

/-- `Encode(e, x)` (a point mass). -/
noncomputable def encode (e x : List Bool) : PMF (List Bool) :=
  out1 impl Alg.encode (paramsWord p) [e, x]

/-- `Eval(F, X)` (a point mass). -/
noncomputable def eval (F X : List Bool) : PMF (List Bool) :=
  out1 impl Alg.eval (paramsWord p) [F, X]

/-- `Decode(d, Y)` (a point mass); `true :: y` is the vector `y`. -/
noncomputable def decode (d Y : List Bool) : PMF (List Bool) :=
  out1 impl Alg.decode (paramsWord p) [d, Y]

/-- `Reverse(d, y)` (a point mass). -/
noncomputable def reverse (d y : List Bool) : PMF (List Bool) :=
  out1 impl Alg.reverse (paramsWord p) [d, y]

/-- The law of `Eval(F, Encode(e, x))`. -/
noncomputable def evalLaw (g : Garbled) (x : List Bool) : PMF (List Bool) :=
  (encode p impl g.2.1 x).bind (eval p impl g.1)

end Algorithms

/-- Correctness (Definition 23.1): for every circuit, every output of `Garble(f)` and every input,
`Decode(d, Eval(F, Encode(e, x))) = f(x)`. -/
def Correct (p : Params) (impl : Impl sig) : Prop :=
  ∀ f : Circuit, IsCircuit p f → ∀ g ∈ (garble p impl f).support, ∀ x : List Bool, IsInput p x →
    ∀ Y ∈ (evalLaw p impl g x).support, ∀ y ∈ (decode p impl g.2.2 Y).support,
      y = true :: f.eval x

/-- Output simulatability (Definition 23.4): for every circuit, every output of `Garble(f)` and
every input, `Eval(F, Encode(e, x)) = Reverse(d, f(x))`. -/
def OutputSimulatable (p : Params) (impl : Impl sig) : Prop :=
  ∀ f : Circuit, IsCircuit p f → ∀ g ∈ (garble p impl f).support, ∀ x : List Bool, IsInput p x →
    ∀ Y ∈ (evalLaw p impl g x).support, ∀ Y' ∈ (reverse p impl g.2.2 (f.eval x)).support,
      Y = Y'

/-! ### Attack Game 23.1 -/

open Classical in
/-- The challenger of Experiment `b` of Attack Game 23.1: the first query `(f, x⁽⁰⁾, x⁽¹⁾)` with a
circuit `f` and inputs `x⁽⁰⁾, x⁽¹⁾` is answered with `(F, Encode(e, x⁽ᵇ⁾))`, `(F, e, d) ← Garble(f)`;
the state records whether it was answered. -/
noncomputable def oblOracle (p : Params) (impl : Impl sig) (b : Bool) :
    Fin 1 × List Bool → StateT Bool PMF (List Bool) := fun q done =>
  if done then PMF.pure ([], done) else
    match decodeArgs 3 q.2 with
    | some [wf, x₀, x₁] =>
      match decodeBy encCircuit wf with
      | some f =>
        if IsCircuit p f ∧ IsInput p x₀ ∧ IsInput p x₁ then
          (garble p impl f).bind fun g =>
            (encode p impl g.2.1 (if b then x₁ else x₀)).map fun X =>
              (encodeTuple [g.1, X], true)
        else PMF.pure ([], done)
      | none => PMF.pure ([], done)
    | _ => PMF.pure ([], done)

/-- Experiment `b` of Attack Game 23.1. -/
noncomputable def oblExp (p : Params) (impl : Impl sig) (b : Bool) (A : Machine 1) :
    PMF (List Bool × Bool) :=
  A.runWith (oblOracle p impl b) (paramsWord p) false

/-- Obliviousness with `λ` bits (Definition 23.2): every adversary has
`cost / advantage² ≥ 2^λ`. -/
def Oblivious (p : Params) (impl : Impl sig) : Prop :=
  ∀ A : Machine 1,
    IndistBits p.secBits A.cost (outputsOne (oblExp p impl false A))
      (outputsOne (oblExp p impl true A))

/-! ### Attack Game 23.2 -/

open Classical in
/-- The challenger of Attack Game 23.2: the first query `(f, x)` with a circuit `f` and an input
`x` is answered with `(F, X)`, `(F, e, d) ← Garble(f)`, `X ← Encode(e, x)`; the state keeps
`(F, X, d)`. -/
noncomputable def authOracle (p : Params) (impl : Impl sig) :
    Fin 1 × List Bool → StateT (Option Garbled) PMF (List Bool) := fun q s =>
  match s with
  | some _ => PMF.pure ([], s)
  | none =>
    match decodeArgs 2 q.2 with
    | some [wf, x] =>
      match decodeBy encCircuit wf with
      | some f =>
        if IsCircuit p f ∧ IsInput p x then
          (garble p impl f).bind fun g =>
            (encode p impl g.2.1 x).map fun X => (encodeTuple [g.1, X], some (g.1, X, g.2.2))
        else PMF.pure ([], s)
      | none => PMF.pure ([], s)
    | _ => PMF.pure ([], s)

/-- The outcome of Attack Game 23.2: whether the query was answered, the forgery `Ŷ`,
`Eval(F, X)` and `Decode(d, Ŷ)`. -/
abbrev AuthOutcome := Bool × List Bool × List Bool × List Bool

/-- Attack Game 23.2: the adversary runs on the parameters against the challenger and outputs
`Ŷ`; the challenger computes `Eval(F, X)` and `Decode(d, Ŷ)`. -/
noncomputable def authExp (p : Params) (impl : Impl sig) (A : Machine 1) : PMF AuthOutcome :=
  (A.runWith (authOracle p impl) (paramsWord p) none).bind fun r =>
    match r.2 with
    | some (F, X, d) =>
      (eval p impl F X).bind fun Y =>
        (decode p impl d r.1).map fun y => (true, r.1, Y, y)
    | none => PMF.pure (false, r.1, [], [])

/-- The adversary wins Attack Game 23.2: `Ŷ ≠ Eval(F, X)` and `Decode(d, Ŷ) ≠ reject`. -/
def AuthWins (o : AuthOutcome) : Prop :=
  o.1 = true ∧ o.2.1 ≠ o.2.2.1 ∧ ¬ IsReject o.2.2.2

/-- Authenticity with `λ` bits (Definition 23.3): every adversary has `cost / Pr[win] ≥ 2^λ`. -/
def Authentic (p : Params) (impl : Impl sig) : Prop :=
  ∀ A : Machine 1, WinBits p.secBits A.cost (prob (authExp p impl A) AuthWins)

/-- The cost: one run each of the five algorithms at their worst-case steps, plus the
description length of each machine. -/
def cost (impl : Impl sig) : ℕ :=
  (impl.machine Alg.garble).time + (impl.machine Alg.encode).time +
    (impl.machine Alg.eval).time + (impl.machine Alg.decode).time +
    (impl.machine Alg.reverse).time +
    ((impl.machine Alg.garble).descLen + (impl.machine Alg.encode).descLen +
      (impl.machine Alg.eval).descLen + (impl.machine Alg.decode).descLen +
      (impl.machine Alg.reverse).descLen)

/-! ### Sanity lemmas -/

/-- The circuit evaluates to `k` bits. -/
theorem length_eval (f : Circuit) (x : List Bool) : (f.eval x).length = f.outs.length := by
  simp [Circuit.eval]

/-- A circuit of every shape exists (all gates `NAND(1, 1)`, all outputs wire `0`), so the
propositions are not vacuous for want of circuits. -/
theorem exists_circuit (p : Params) : ∃ f, IsCircuit p f :=
  ⟨⟨List.replicate p.gates (0, 0), List.replicate p.outputs 0⟩, by simp, fun g hg => by
      rw [List.mem_replicate] at hg
      rw [hg.2]
      omega, by simp, fun o ho => by
      rw [List.mem_replicate] at ho
      rw [ho.2]
      omega⟩

/-- The output `true :: y` of `Decode` is not `reject`. -/
theorem not_isReject_true (y : List Bool) : ¬ IsReject (true :: y) := by
  simp [IsReject]

end Garbling

/-- An oblivious, output-simulatable garbling scheme for NAND circuits of shape `(n, s, k)` at the
parameters `p`: correctness (`0`), obliviousness (Definition 23.2, `1`) and output simulatability
(Definition 23.4, `2`). -/
def ObliviousGarbling (p : Garbling.Params) : Primitive where
  Params := Garbling.Params
  params := p
  encodeParams := Garbling.paramsWord
  Alg := Garbling.Alg
  sig := Garbling.sig
  PropIndex := Fin 3
  prop i p impl :=
    if i = 0 then Garbling.Correct p impl
    else if i = 1 then Garbling.Oblivious p impl
    else Garbling.OutputSimulatable p impl
  cost _ impl := Garbling.cost impl

/-- An oblivious, authentic, output-simulatable garbling scheme at the parameters `p`:
correctness (`0`), obliviousness (`1`), authenticity (Definition 23.3, `2`) and output
simulatability (`3`). -/
def AuthenticGarbling (p : Garbling.Params) : Primitive where
  Params := Garbling.Params
  params := p
  encodeParams := Garbling.paramsWord
  Alg := Garbling.Alg
  sig := Garbling.sig
  PropIndex := Fin 4
  prop i p impl :=
    if i = 0 then Garbling.Correct p impl
    else if i = 1 then Garbling.Oblivious p impl
    else if i = 2 then Garbling.Authentic p impl
    else Garbling.OutputSimulatable p impl
  cost _ impl := Garbling.cost impl

end Foundations
