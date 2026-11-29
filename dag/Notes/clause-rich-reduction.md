---
title: Transfer from ordinary gap-SVP for formulas with many clauses
refs: [theorem:OpenProblems.HighSparkGapSVP_V2.ordered_clause_presence_circuit, definition:ClauseRichPreprocessing, definition:BoundedHighSparkMixing, definition:HighSparkGraphCompiler, definition:Open_HighSparkGapSVP_V2]
supersedes: high-spark-graph-embedding
tags: [lattices, gapsvp, reduction, circuits]
---

# Transfer from ordinary gap-SVP for formulas with many clauses

Write n for the number of variables and c for the number of clauses in PR #304. Taking Theorem 1.3 of Wan, version 2, as a literature input, there is a fixed polynomial P such that the exact V2 specification holds for all n ≥ 4 and c ≥ max(n,P(n)). The polynomial can have large degree. This is a paper-level deduction. The formal components cover the indicator circuit, integral radius normalization, rectangular completion, simultaneous mixing, and graph circuit. The literature input and their full asymptotic composition are external to the Lean proof.

## A representation whose size depends only on n

There are M=(2n)³ ordered triples of signed literals. For each triple, compute a flag indicating whether it occurs in the input. For each input clause use the product of its three matching one-hot coordinates, and take the Boolean OR over the c products. This costs at most 1+8cM arithmetic gates using 0, 1, and arithmetic. The flags retain satisfiability, including for repeated clauses, repeated literals and tautologies. Given a length-M bitmap, an ordinary Boolean algorithm can output a CNF containing the indicated clauses in a fixed order in time polynomial in n. There are at most 2^M different bitmaps, independently of c.

## A source lattice with common integer thresholds

Apply the deterministic polynomial-time reduction for 8-GapSVP in the ℓ₁ norm to that canonical Boolean instance. Write B₀ for its full-column-rank integer basis and t>0 for the rational radius. Its dimensions and the bit lengths of its entries and radius are bounded by polynomials in n. Fix an integer H≥1 at least as large as every radius for this n, for example a power of two from the output bit bound. Its bit length is polynomial in n. Multiply the entire basis by the positive integer (floor(H/t)+1). A YES image has a nonzero vector of norm at most 2H, since t·(floor(H/t)+1)≤H+t. In a NO image every nonzero vector has norm at least 8H. Use common integer thresholds Y=2H and G=8H.

Choose common row and column dimensions by bounding the largest output dimensions. Add missing columns on new, separate rows, each with its own diagonal entry G, and fill unused rows by zeros. These operations preserve the YES bound, the NO bound and full column rank. Additional zero rows ensure that the sum m of the resulting row and column counts exceeds M and is at least n. All dimensions and entry bit lengths remain polynomial in n. This places the family-size condition in #311 within reach because 2^M<2^m.

A single coefficient bound works for all YES inputs. If the padded basis has d columns and height at most b≥1, select a nonsingular d-row minor. Its integer determinant has magnitude at least one. Cramer's rule applied to a shortest witness of norm at most Y gives each coefficient magnitude at most d! b^(d−1)Y. Thus R=d·d! b^(d−1)Y suffices and has polynomial bit length. Choosing that minor is only needed to prove the bound. It is not an operation of the reduction circuit.

## Resource bounds in the original input shape

Apply rectangular_to_graph from PR #311 to the family indexed by the M-bit bitmaps. Take U to bound 256, m, b, R, Y and G. Its bit length is polynomial in n. First choose an auxiliary L₀ with 16 log₂ U ≤ 8L₀ and L₀ polynomial in n. The theorem supplies one prime q≤2^(8L₀) and one eight-bit mixing matrix for all the bitmaps. Both can be fixed for this n. Evaluating the graph output from the bitmap is deterministic polynomial size with those constants as advice. Concretely, simulate the polynomial-time basis reduction and the integer scaling and padding operations with Boolean circuits. Boolean AND, NOT and OR have constant-size arithmetic implementations on bits over the prime field. Horner evaluation in base two recovers basis entries modulo q, with subtraction for signed values. The basis completion and the graph matrix admit polynomial-size arithmetic circuits, as also shown by the explicit square graph compiler in PR #312. All constant residues can be synthesized from 0 and 1 with polynomially many gates, since log₂ q is polynomial in n.

There is consequently a polynomial W(n) bounding everything after the bitmap circuit, including the cost of outputting all 2m² entries. Total size is at most 1+8cM+W(n). Choose P to dominate W, m, L₀ and M, increasing it for finitely many small n if needed. For c≥P(n), the row count 2m is at most 64(n+c+1)², q≤2^(8(n+c+1)), and the total circuit size is at most 64(n+c+1)⁴. The graph has N=2m and k=ceil(m/2). The YES radius is positive by construction, its doubled value is strictly below q, and k<q follows also from the modulus envelope (which exceeds 255m when the chosen YES and height bounds are positive). These are the dimensions and inequalities of #304.

For every fixed degree of P, the family c=ceil(P(n)) eventually lies outside the shared-prefix enumeration bound in PR #306. Its gate count there is exponential in n, while c is polynomial in n. Conversely, this polynomial padding argument gives no bound of the required degree on the rows and gates at c=n. Settling that range still requires a new argument.

The earlier graph-embedding note claimed that two tensor factors amplify a one-copy ℓ₁ gap of 3/2 to 9/4. The general product identity used for that inference is false. Appendix A of version 2 has a lattice of minimum 9 whose tensor square contains a vector of norm 80. The graph and bounded mixing lemmas have independent Lean proofs in HighSparkGraphCompiler and BoundedHighSparkMixing. RectangularGapCompletion supplies the later completion and common-prime bound used above.

The literature input is Theorem 1.3 for p=1 in the September 2026 revision. Appendix A of that revision gives a counterexample to general multiplicativity of the ℓ₁ lattice minimum under tensor products. The construction above invokes the revised hardness theorem. [Wan, arXiv:2608.12664v2](https://arxiv.org/html/2608.12664v2)
