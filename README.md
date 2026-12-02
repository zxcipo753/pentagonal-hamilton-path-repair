# Cycle-rank bounds for Hamilton path repair in pentagonal truncations

Peiwei Wu and Qian Peng

**[Read the paper (PDF)](main.pdf)** · [LaTeX source](main.tex) · [Cite the archived paper and supplement](https://doi.org/10.5281/zenodo.24745836)

## The path-repair theorem

Consider a cubic graph obtained by replacing every vertex of a cyclic Haar graph by a pentagon. The two shores of the Haar graph are copies of a prime field, and the five matching offsets are the powers of an element of order five. The starting path visits every vertex except one and has the gate and shield arrangement in Definition 1 of the paper. Its strict tail visits a set of pentagons. Contract each pentagon to a vertex and take the subgraph induced by this set.

If this induced graph has cycle rank at most six, the prescribed path can be repaired. The moves are endpoint rotations at either end, at most one exchange removing and inserting at most two edges, and further endpoint rotations. After these moves one endpoint is adjacent to the omitted vertex. The bound applies to every admissible prime and imposes no bound on the length of the tail.

## Proof and computation

| Step | Where to check it |
|---|---|
| A failed rank-six path forces six attainable blocks arranged on a hexagon. Two paths around it give complementary sets of matching edges. | Section 2 and the Lean modules `SixResidual`, `SixWeightProfile` and `ComplementaryOpenings`. |
| The six intervening corridors can have arbitrary length. Rotations and the permitted exchange lift through these corridors. | Section 3 gives the geometric argument. The Lean modules `SocketLift` and `ContractedGate` check the elementary path identities. |
| The finite search leaves 40 rows on five marked configurations. The possible matching offsets eliminate all five. | Section 4, the C++ search, the Python arithmetic checks and the `RemainingFive` Lean module. `CleanReplay` also verifies the clean nonsparse cover. |

The full physical-path theorem uses the manuscript's reduction and lifting arguments together with the finite computations. The [verification guide](verification/README.md) identifies the exact statements checked by Lean and the separate scope of the executable searches.

## Reproduce the checks

From a checkout of this repository, regenerate the finite tables with Python 3.9 or later and a C++17 compiler available as `c++`.

```sh
cd verification
python3 -B papers/rank-six/verify_rank_six.py
```

For the Lean checks, use the Lean toolchain manager `elan` and run the following from the same `verification` directory. The toolchain file selects Lean 4.19.0 and the Lake manifest pins the dependencies.

```sh
lake exe cache get
lake build +PrimeRankFive
python3 -B papers/rank-six/verify_lean.py
```

To rebuild the paper, run `tectonic main.tex` from the repository root.

## Citation

Peiwei Wu and Qian Peng, *Cycle-rank bounds for Hamilton path repair in pentagonal truncations* (2026). [Version DOI](https://doi.org/10.5281/zenodo.24745836) · [Earlier rank-six version](https://doi.org/10.5281/zenodo.24744296).

## Author contributions and use of AI

Peiwei Wu and Qian Peng pursued the rank-six repair question arising from their previous rank-five work. They used Codex to develop the mathematical reductions, implement the finite searches, write and test the Lean components, and draft and revise the manuscript.

## License

The manuscript and original research files are available under [CC BY 4.0](LICENSE.md).
