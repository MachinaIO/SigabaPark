---
title: Exact finite column-sum advantage for the cyclic matrix
refs: [theorem:OpenProblems.StructuredLWEHardness.high_spark_nonlinear_lwe_hardness, solution:OpenProblems_StructuredLWEHardness_high_spark_nonlinear_lwe_hardness/Sub_column]
tags: [finite-probability, linear-algebra]
---

Take the prime 769, dimension 64, error radius 1, dual threshold 64 and test radius 128. The 128 rows are indexed by the distinct powers of 5 in its multiplicative subgroup of order 128. The columns evaluate the powers of degrees 1 through 64 on this subgroup. Each column sums to zero. The Vandermonde argument gives spark greater than 64, and the integer dual lattice has no nonzero vector of L1 norm at most 64.

A sum of one sample column therefore has the same residue as the sum of 128 integer errors from the interval [-1,1]. The centered-radius test accepts with probability one. For a uniform matrix the same sum is uniform over 769 residues, exactly 257 of which pass. The advantage is 512/769, strictly greater than 1/4. The finite circuit uses only inputs and addition to compute the sum and has the prescribed number of gates, with unused gates filled by legal instructions.

The linear zero-advantage statement assumes the chosen linear functional is nonzero on the image of the matrix. The all-ones functional used here vanishes on that image, and its integer L1 norm 128 exceeds the dual threshold. These facts account for the different conclusions.
