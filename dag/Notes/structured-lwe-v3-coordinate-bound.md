---
title: The unit-error case of the V3 structured-LWE hardness card
refs: [theorem:OpenProblems.StructuredLWEHardness_V3.dual_attack_free_nonlinear_lwe_hardness, theorem:OpenProblems.StructuredLWEHardness_V3.two_le_error_bound_of_l2_dual_attack_free]
tags: [structured-lwe, parameter-bound]
---

Let the positive modulus be $q$, and fix any row $i$ of the matrix. The integer vector $q e_i$ is nonzero, reduces to zero modulo $q$, and has squared Euclidean norm $q^2$. The V3 dual condition therefore implies $4q^2 \le B_e^2 q^2$, hence $B_e \ge 2$. The V3 hardness card has at least 128 rows, so the unit-error case follows by contradiction for every allowed matrix and circuit. The advantage bound for larger errors remains open.
