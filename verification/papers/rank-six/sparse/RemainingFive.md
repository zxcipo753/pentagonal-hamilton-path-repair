# Five residual cores in the prime Haar quotients

The input consists of the thirty one-sparse rows and ten two-sparse rows in
`../exchange/sparse-one-unrepaired.txt` and `../exchange/sparse-two-unrepaired.txt`.
Lean reconstructs the six ordered corridor endpoint pairs in each core from
the rim-degree equations, the side mask, and the order and directions of the
five pieces preceding the shield piece. The theorem `exact_raw_input` checks
the forty row encodings byte for byte against those two files.

Fix the shield at address 0 on the first shore and normalize its incoming and
outgoing marked sides to colours 1 and 4. Each ordinary mark can reflect its
local pentagon independently. The 32 sign patterns therefore cover the local
colour choices of each row. No row allows a period-three word. The deduction
of period three from the fifth-root norm for primes outside 11, 31, 41 and 61
belongs to the preceding geometric and number-theoretic argument. The prime
11 has a separate repair theorem.

For 31, 41 and 61 the Lean check enumerates all nonidentity fifth roots in
the prime field, retaining orientations that return to 0 and meet the
specified shield colours. The resulting list has sixteen entries including
the two choices for the direction of the gate pentagon.

The geometric reduction to the first-neighbour test is a paper argument.
Every nonhexagon edge in the augmented strict-tail quotient is forced in the
prepared closed tail. Every occupied unmarked block has augmented degree two.
Contract the prescribed stretch from shield port 2 through the gate to its
other quotient neighbour Y. The first landing of each of the twelve exterior
stubs is now an occupied unmarked block. Two stubs that land together, or at
adjacent unmarked blocks, must lie on the same corridor. In this instance
these length-zero and length-one tests suffice. The checker also counts the
known edge incidences at each landing, checks its contacts to the six marks,
and excludes a landing in a mark, in the gate, or in the hole block. Exclusion
of the hole block and the degree bounds are hypotheses supplied by the
geometric reduction.

The only entry meeting these tests is the third core, with prime 31,
multiplier 2, sign mask 12 and the negative gate direction. Both rows of
that core require the defect pentagon to occur immediately after the left
mark in corridor 3. The mark has address 14 and the mate block of gate
port 3 has address 2. Both are on the first shore. The theorem
`forty_rows_excluded` checks the required opposite-shore test against every
input row.

The declarations in `RemainingFive.lean` use `decide +kernel` in Lean 4.19.0
with the standard library. The file checks the finite model. A theorem about
all physical reverse-normal paths additionally requires the geometric
reductions that give the five cores. Run the following in this directory.

```sh
lean RemainingFive.lean
```
