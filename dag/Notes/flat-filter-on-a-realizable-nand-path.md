---
title: Exact flat-filter bias on a realizable 4096-edge NAND path
refs: [definition:WE_CircuitSAT_Capped, definition:PathFilter, theorem:PathFilter.kernelWeight, theorem:PathFilter.totalRecurrence]
tags: [witness-encryption, fourier-analysis, linear-algebra]
---

The universal flat quadratic filter studied in [PR 263, pinned research note](https://github.com/MachinaIO/SigabaPark/blob/69cebf44169594700aa339c8df999e7f270bcb1b/dag/Notes/optimal-anchored-quadratic-fiber-filter.md) has a concrete YES instance in the registered statement class on which even a constant-success decoder needs more than $2^{1397}$ independent, explicitly issued packets. A decoder restricted to one witnessed parity per packet needs more than $2^{2922}$. These bounds concern the specified packet law. A circuit-specific encoder can recognize the example cheaply.

### A path in the registered statement class

Use the wire numbering in `Def_WE_CircuitSAT`. Set $p_0=1$, $p_1=2$, and $p_{j+2}=129+j$ for $0\le j<4096$. Gate $j$ computes NAND of wires $p_j,p_{j+1}$, writing $p_{j+2}$. Every reference is backwards or an input, each parent pair is distinct, and the last wire is 4224. The graph of pairs of distinct nonconstant parent wires is exactly the path on $p_0,\ldots,p_{4096}$, with 4096 edges. The other 127 trace coordinates are isolated and add zero rows and columns to the polar matrix. This is a graph on wire labels before semantic circuit simplification, as used in the cited filter.

For input bits $(0,0)$ on the first two wires, the gate outputs repeat $1,1,0$, so gate 4095 returns one. The input pair $(0,1)$ gives the repeating outputs $1,0,1$, $(1,0)$ gives $1,1,0$, and $(1,1)$ gives $0,1,1$. There are thus $3\cdot 2^{126}$ accepting inputs. In particular, this example tests completeness on a legal circuit with a known accepting witness.

### Exact rank moment

Write $M_v=\mathbb E[2^{\operatorname{rank}_{\mathbf F_2}(B)/2}]$, where $B$ is the symmetric zero-diagonal adjacency matrix of a path on $v$ vertices, with independent fair edge bits. An isolated first vertex contributes no rank. When the first edge is present, the first equation of $Bx=0$ forces $x_2=0$, and the second uniquely fixes $x_1=b_2x_3$ (or $x_1=0$ if no third vertex exists). All remaining equations reduce to the suffix kernel. Removing these two vertices therefore removes rank two for either value of the second edge bit. Starting at $M_0=M_1=1$ gives
$$
M_{v+2}=\tfrac12 M_{v+1}+M_v.
$$

`PathFilter.kernelWeight` proves by explicit equivalences that the number of binary solutions of the vertex equations, times the square of the greedy pivot weight, is $2^v$ for every edge mask on a nonempty path. The equations in `PathFilter.radical` compare the left and right edge-weighted neighbor bits at each vertex, precisely the coordinate equations of $Bx=0$ in characteristic two. The usual kernel-cardinality formula $|\ker B|=2^{v-\operatorname{rank} B}$ then identifies the pivot weight with $2^{\operatorname{rank} B/2}$. The Lean statement uses the coordinate equations directly. It contains no dependency on a matrix-rank oracle. `PathFilter.totalRecurrence` independently proves $T_{e+2}=T_{e+1}+4T_e$ for the *sum* of this weight over all $2^e$ edge masks, with initial sums $T_0=1,T_1=3$. Thus $M_{e+1}=T_e/2^e$.

The exact integer $T_{4096}$ has 5559 binary digits. In particular $2^{1462}<M_{4097}<2^{1463}$, with $\log_2 M_{4097}$ approximately 1462.49413. Under the flat filter's optimality formula the largest witnessed parity bias is $c=1/M_{4097}$. The formula refers to response $c$ on every legal feature vector and zero on every other nonzero frequency before circuit conditioning. A smaller achievable common bias only increases the packet bounds.

### Independent repetition and the cost comparison

For the single witnessed parity, the two plaintext bits give complementary Bernoulli laws with parameters $(1\pm c)/2$. Their Hellinger affinity (sum of square roots of pointwise probability products) is $\sqrt{1-c^2}$. Affinities multiply across independent samples. Cauchy-Schwarz applied to $|p-q|=|\sqrt p-\sqrt q|(\sqrt p+\sqrt q)$ gives $\operatorname{TV}(P,Q)\le\sqrt{1-\rho(P,Q)^2}$. Consequently the total variation of $t$ readouts is at most $\sqrt{1-(1-c^2)^t}\le\sqrt t\, c$. For uniform plaintext an optimal test has success $(1+\operatorname{TV})/2$. Even success $3/4$ requires $t\ge M_{4097}^2/4>2^{2922}$. For the registered error $\delta=2^{-128}$ the same argument gives $t\ge(1-2\delta)^2 M_{4097}^2$. Conversely, when bias $c$ is attained, majority with $t\ge 2c^{-2}\log(1/\delta)$ suffices by Hoeffding's inequality. These bounds count readouts for a fixed accepting witness.

There is also a weaker lower bound that applies to arbitrary processing of the complete packet $(C,S)$ from the cited scheme. Let $P_0,P_1$ be its laws for the two messages. Use counting characters and density relative to the uniform law on packet bits. The Fourier coefficients of the difference density are differences of character expectations. Even characters ignore the signed body and have zero difference. For odd characters the independent uniform syndrome mask kills frequencies outside the affine syndrome slice. The anchor excludes frequency zero on that slice. Flatness leaves exactly the accepting feature vectors, one per accepting assignment (all input bits occur as linear features). The surviving differences have magnitude $2c$. Parseval and Cauchy-Schwarz give $\operatorname{TV}(P_0,P_1)\le c\sqrt{3\cdot 2^{126}}\le 2^{64}/M_{4097}$. The product-law telescoping bound gives $\operatorname{TV}(P_0^{\otimes t},P_1^{\otimes t})\le t\operatorname{TV}(P_0,P_1)$. Hence full-packet decoding with success $3/4$ requires $t\ge M_{4097}/2^{65}>2^{1397}$. Supplying the fixed statement and a fixed accepting witness to this test preserves the bound.

The raw repeated-packet encoding emits at least one ciphertext bit per copy. The registered encoder writes at most one output cell per step, and `WE.cost` includes its worst-case time. Thus the packet count alone violates $2^{100}$ for this particular encoding, even at error $1/4$. This is a necessary output-length bound, without a machine implementation or a clock measurement. Correlated batches, circuit-specific filters that exploit the affine slice, or another response profile would require a fresh calculation. This example has just two relevant primary inputs and permits cheap circuit simplification. It supplies no lower bound on witness encryption in general and makes no quantum hardness claim.

### Reproducible finite controls

Python 3, using rational and integer arithmetic for every asserted bound. The row-reduction check starts from literal bit matrices, independently of the pivot recurrence.

```python
from fractions import Fraction

def gf2_rank(rows):
    pivots = {}
    for row in rows:
        while row:
            col = row.bit_length() - 1
            if col not in pivots:
                pivots[col] = row
                break
            row ^= pivots[col]
    return len(pivots)

def rank_of_mask(v, mask):
    rows = [0] * v
    for i in range(v - 1):
        if mask >> i & 1:
            rows[i] |= 1 << (i + 1)
            rows[i + 1] |= 1 << i
    return gf2_rank(rows)

total = [1, 3]
for e in range(2, 4097):
    total.append(total[-1] + 4 * total[-2])
for v in range(1, 13):
    ranks = [rank_of_mask(v, m) for m in range(1 << (v - 1))]
    assert all(r % 2 == 0 for r in ranks)
    assert sum(1 << (r // 2) for r in ranks) == total[v - 1]
moment = Fraction(total[4096], 1 << 4096)
assert total[4096].bit_length() == 5559
assert (1 << 1462) < moment < (1 << 1463)
assert moment**2 / 4 > (1 << 2922)
assert moment / (1 << 65) > (1 << 1397)

def wire(i):
    return [1, 2][i] if i < 2 else 127 + i

gates = [(wire(i), wire(i + 1)) for i in range(4096)]
assert len(set(gates)) == 4096
assert all(0 < a < b < 129 + j for j, (a, b) in enumerate(gates))
def output(x, y):
    vals = [True, x, y] + [False] * 126
    for a, b in gates:
        vals.append(not (vals[a] and vals[b]))
    return vals[-1]
assert [output(x, y) for x in [False, True] for y in [False, True]] == [
    True, True, True, False]
```
