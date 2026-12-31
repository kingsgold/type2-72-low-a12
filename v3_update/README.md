# A catalogue of 1,348 binary Type II [72,36,12] codes

Zining Li, Independent Researcher | v3.0.0

The catalogue contains 142 inequivalent codes with fewer than 264 words of
weight 12. Two attain the catalogue minimum of 66. Blocks B and C add 156
classes to block A, including 12 below 264. The smallest counts at group
orders 10 and 144 fall from 246 to 186 and from 270 to 258, respectively.
These comparisons refer to the supplied matrices. The existence of a binary
Type II [72,36,16] code remains OPEN.

## Run the complete check

Use Linux, Python 3.10 or later (standard library), a C++17 compiler named
`c++` (GCC or Clang), and the official Lean 4.36.0 distribution including
`leanchecker`. Preinstall the toolchain named in `lean-toolchain`. With its
**real bin directory** on PATH, run from the directory containing this file:

```sh
env -i PATH="$PATH" python3 -IB verify_all.py
```

For an installation managed by elan, point PATH at the distribution before
clearing the environment. The following command selects it explicitly:

```sh
bin="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin"
env -i PATH="$bin:/usr/bin:/bin" python3 -IB verify_all.py
```

The verifier builds in a temporary directory and uses no network, package
manager or files from earlier versions. Leave several minutes for a serial
run. A successful run ends with

```text
PASS codes=1348 below264=142 negative=6 modules=9 theorems=72
```

## Matrices and checks

Read `part1.txt`, `part2.txt` and `part3.txt` in order. Each header gives
an ID, the expected number of weight-12 words and the expected order of the
coordinate automorphism group. The next 36 lines give a binary matrix P;
the generator is [I | P], with I the 36 by 36 identity. A001 to A1192 form
the comparison set. B001 to B151 and C001 to C005 are the two additions.
The threshold counts in these disjoint blocks are 130, 7 and 5.

`check.cpp` tests self-duality and divisibility of weights by four, then
lists all words of weight at most 12 using the two information sets. It
compares exact integer arrays, without digests. All 1,348 arrays differ,
separating 907,878 pairs. It computes the full group order for each matrix
by testing realizable images along a stabilizer chain. Each successful leaf
must map the generator rows into the target code. The group computation
does not assume that the minimum words span the code.

`verify_all.py` accepts a coordinate permutation as a positive control. It
also requires exit 1 for a flipped bit, a weight-preserving swap within one
row, a lost row, a false word count, a false group order and a permuted copy
presented as a different class.

The nine `lean/` modules import only `Init`. Each runs with `--trust=0`,
then `leanchecker --fresh`; the script checks the declared dependencies
of all 72 theorems. Only `propext`, `Classical.choice` and `Quot.sound` are
allowed. These arithmetic lemmas include conditional restrictions on
order-five actions. Lean does not certify the matrices, the C++ program or
the completeness of any search. The package verifies the catalogue, not the
search that produced it.

Code: MIT (see `LICENSE`). Data and documentation: CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/).
