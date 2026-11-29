---
title: A binary-distance source for the rectangular lattice reduction
refs: [definition:BinaryKernelLift, theorem:OpenProblems.BinaryKernelLift.signed_lift_rectangular_gap, definition:RectangularGapCompletion]
tags: [lattices, binary-codes, spark, reduction]
---

Let B be a signed integral m by n check matrix of height at most b. On YES instances require a nonzero integer vector x with Bx=0 and ‖x‖₁≤w. On NO instances require that every nonzero binary vector in the kernel of B modulo 2 has Hamming weight at least D, where D>2w. The theorem signed_lift_rectangular_gap supplies the (n+m) by n source C obtained by stacking I above DB. It gives YES coefficient and output bounds R=Y=w and NO lower bound G=D for the rectangular graph compiler. Its source height is at most max(1,Db). The subsequent square completion has dimension 2n+m.

Integer kernel vectors with a nonzero reduction mod 2 have L1 norm at least the Hamming weight of that reduction. If all entries are even, division by two preserves the integral kernel and decreases the positive L1 norm. This proves the NO bound for exact kernel vectors. A nonzero residual Bx costs at least D in the lower block. The checked small-constant gate bound adds at most mn+2(⌊log₂D⌋+1)+2 gates to a shared circuit computing the entries of B from the given inputs. The construction first synthesizes D in binary, then scales all entries in parallel with one multiplication per entry. The constant wires for the identity block are shared by all outputs.

The 0/1 matrix with rows (1,1,0), (1,0,1), (0,1,1) has binary null vector (1,1,1). Its determinant is −2, hence its integer kernel has no nonzero vector. The theorem triangle_nonlift checks both statements. A binary minimum-distance construction therefore still needs a signed integer lift on the YES side for this application. A SAT-indexed check matrix with that lift, the NO distance, and the dimension and circuit bounds of the V2 card remains open.
