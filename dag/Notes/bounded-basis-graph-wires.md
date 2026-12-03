---
title: Compiling the integral graph construction in the V2 circuit model
refs: [definition:HighSparkBasisWires, theorem:OpenProblems.HighSparkGapSVP_V2.basis_graph_wire_count, theorem:OpenProblems.HighSparkGapSVP_V2.spec_of_bounded_basis, theorem:OpenProblems.HighSparkGapSVP_V2.exists_dense_bounded_basis_source, theorem:OpenProblems.HighSparkGapSVP_V2.dense_variable_polybit_high_spark_reduction]
tags: [gapsvp, circuits, high-spark]
---

For a source circuit of size `s` producing the entries of an integer basis `B` modulo `q`, let `m` be its dimension and `D` the scaling factor. The output graph is the vertical concatenation of `−((D I + A)B)ᵀ` and `I`, with `A` the shared byte-valued mixer. A single table of 256 wires supplies the values 0 to 255. Given a residue `D mod q < 2^L`, binary expansion uses exactly two additional wires per bit, including leading zeroes. Each of the `m²` top entries uses one scale multiplication, `m` multiply-add pairs and one subtraction from zero. The identity block selects existing constant wires. The total is exactly `s + 256 + 2L + m²(2m+2)`. Source wires persist across every extension.

For `p=n+c+1 ≥ 4`, sufficient budget bounds are `s ≤ 16p⁴`, `m³ ≤ 8p⁴` and `L ≤ 8p`. The sharp compiler statement also applies when these separate sufficient bounds fail. The modulus cap makes `L=8p` available for any scale residue. The full gate budget already implies the required ambient dimension cap.

The source contract concerns ordinary integer square bases. It asks for a modulus in the V2 range starting at 256, invertibility modulo that prime, a common bound `b` on entry magnitudes, and strictly fewer than `2^m` distinct bases. On a satisfiable formula, some nonzero coefficient vector has norm at most `R` and its image has norm at most `Y`. On an unsatisfiable formula, all nonzero coefficient vectors have image norm at least `G > 2Y`. With `a=255m`, set `D=a+4aY+2R+1` and `τ=R+(D+a)Y`. The exact no-wrap assumption is `(1+(D+a)b)·2τ < q`. Rank and circuit-size constraints are included in the Lean contract.

Mixing on the image of the basis map permits different formulas to share a basis. The strict source gap ensures that any formulas sharing one basis agree on satisfiability. The compiled reduction has dimension `N=2m`, spark bound `⌈m/2⌉`, and radii `τ,2τ`. The pointwise theorem proves these conclusions for every input with a given source. Source existence for the dense-variable regime is the outstanding obligation on this route.
