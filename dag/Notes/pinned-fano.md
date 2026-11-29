---
title: A fixed bank of signings can miss every integral lift on some inputs
tags: [binary-code, gap-reduction, signing]
refs: [definition:BinaryKernelLift]
---

# Fixed signings and integral YES witnesses

Consider a restricted source-conversion strategy. For each input shape, fix a bank of masks with entries in {−1,+1}. Multiply each input binary check matrix entrywise by each mask. A YES input is required to have a nonzero integer kernel in at least one resulting matrix. Even matrices with a unique nonzero binary kernel word can require exponentially many masks for this strategy.

Let F be the 3 by 7 binary matrix whose columns are the nonzero 3-bit vectors. A line is a triple of columns with binary sum zero. There are seven lines. Up to column signs there are exactly 32 signed versions of F: the columns contain 12 ones and the first one in each of seven columns can be normalized to +1. For 16 versions, exactly four line determinants vanish over the integers; for the other 16, exactly six vanish. This count can be reproduced by the following Python code.

```python
from itertools import combinations, product
from collections import Counter

def lifts(j):
    rows = [i for i in range(3) if j & (1 << i)]
    for tail in product((1, -1), repeat=len(rows)-1):
        column = [0]*3
        for i, sign in zip(rows, (1, *tail)):
            column[i] = sign
        yield column

def det(a, b, c):
    return sum(a[i]*(b[(i+1)%3]*c[(i+2)%3]-b[(i+2)%3]*c[(i+1)%3])
               for i in range(3))

lines = [(i,j,k) for i,j,k in combinations(range(1,8),3) if i^j^k == 0]
counts = Counter(sum(det(*(h[j-1] for j in line)) == 0 for line in lines)
                 for h in product(*(lifts(j) for j in range(1,8))))
assert counts == {4:16, 6:16}
```

For t ≥ 1, use 7t+1 columns: a common anchor a and t blocks of seven variables. For each tuple of t lines form a matrix with 11t rows, eleven per block:

* Three fixed rows implement F in that block.
* One fixed row takes the sum of its seven variables and the common anchor.
* Seven rows pin each variable outside the selected line to zero using a unit row, and are zero rows on the line.

The shape, all F entries, and all anchor-row entries are independent of the chosen tuple. Over the binary field the three selected columns have rank two and sum to zero, so each block selects either the entire line or nothing. The anchor row forces each selection bit to equal a. There is exactly one nonzero binary word, of weight 3t+1.

If any signed matrix has a nonzero integral kernel vector, divide by the highest power of two common to all its coordinates. Its binary reduction must be this unique word. All three coordinates on each selected line are odd, and the pinned coordinates vanish integrally. Consequently the signed line determinant vanishes in every block. A fixed mask therefore accommodates at most 6^t of the 7^t matrices. Fewer than (7/6)^t masks miss some input entirely, even if the integral witness is allowed arbitrary norm. The per-mask count is sharp. For the all-positive mask, six lines have one column equal over the integers to the sum of the other two. On each such line choose the two summand coefficients −1 and the sum coefficient +1; taking anchor +1 satisfies every tie row. This gives lifts of norm 3t+1 on all 6^t tuples of these lines. Separately, each individual input admits a signing and a unit-magnitude lift on its binary support: each F row meets a line evenly, and the anchor row meets the support four times, so signs can balance every row.

The bound improves to (4/3)^t by restricting each choice to four lines. The omitted lines (1,2,3), (1,4,5), and (2,4,6) are dependent for every signing, since their columns live in two coordinate rows. At most three of the four remaining lines can therefore be dependent in a fixed signing. The all-positive signing attains three, because its only independent line is (3,5,6). This preserves the same dimensions and binary nullity.

This rules out a polynomial-size, input-independent bank of incidence sign masks as a general conversion for arbitrary binary check inputs. It permits input-dependent signing circuits and SAT-specific sources. The example supplies only YES matrices and makes no claim about the unrestricted V2 reduction.
