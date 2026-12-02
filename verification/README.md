# Proof sources and reproducibility

The rank-six argument has three parts. Structural lemmas reduce a hypothetical failed repair to a marked hexagon with two attainable openings. Finite programs test its possible local layouts. To conclude a theorem about paths in the original graph, one also has to justify the representation of a physical path and the lifting of a repair from the finite layout. The paper gives the scope of these steps. The checkers below establish particular lemmas and computations; they do not output a single Lean theorem for rank-six repair in the original graph.

## Run the checks

Start in this directory (`verification/`). Install [Elan](https://lean-lang.org/install/), Git, Python 3.9 or later and a C++17 compiler available as `c++`. The first Lean build needs network access to the Lean distribution, mathlib, and their public upstream dependencies.

The finite computation is independent of the Lean installation:

```sh
python3 -B papers/rank-six/verify_rank_six.py
```

This builds five C++ programs from source in a temporary directory, regenerates the nonsparse and sparse search results, checks their counts and files against the saved outputs, and tests the forty residual rows against the exceptional prime parameters in Python. Files under [exchange](papers/rank-six/exchange/), [prefix](papers/rank-six/prefix/) and [sparse](papers/rank-six/sparse/) hold the inputs, outputs and corresponding programs.

For the graph theorems at lower ranks and the rank-six formal components, run:

```sh
lake exe cache get
lake build +PrimeRankFive
python3 -B papers/rank-six/verify_lean.py --jobs 2
```

The first command obtains compiled mathlib dependencies. The second builds the rank-at-most-five theorem, including the earlier finite atlas for the prime 11. The third builds the prerequisites used directly by the rank-six supplement, then compiles its seventeen modules in dependency order in an empty temporary directory. On Apple Silicon running macOS 26, set `export MACOSX_DEPLOYMENT_TARGET=14.0` before the first build for the native checks compiled by Lean 4.19.0.

The 110-vertex atlas contains 832 native-decision cells. If building them together exhausts memory, build them sequentially after fetching the cache:

```sh
for file in FiveColourCells/Cell_*.lean; do
  name=${file##*/}
  lake build "+${name%.lean}" || exit 1
done
lake build +PrimeRankFive
python3 -B papers/rank-six/verify_lean.py --jobs 1
```

## What to read

| Question | Entry point |
|---|---|
| What does the rank-at-most-five theorem say about a path in the graph? | [PrimeRankFive.lean](PrimeRankFive.lean), theorem `prime_rank_five_adverse_repairs` |
| Which geometry and weights are forced at rank six? | [SixResidual.lean](papers/rank-six/sparse/SixResidual.lean), [ComplementaryOpenings.lean](papers/rank-six/sparse/ComplementaryOpenings.lean) and [SixWeightProfile.lean](papers/rank-six/sparse/SixWeightProfile.lean) |
| How does Lean check a modeled sequence of rotations and an exchange? | [ExplicitReplay.lean](papers/rank-six/prefix/ExplicitReplay.lean) |
| Where are all 17,904 clean certificates checked? | [CleanReplay.lean](papers/rank-six/prefix/CleanReplay.lean) loads [clean-replays.txt](papers/rank-six/prefix/clean-replays.txt) and checks the normalized clean models using native reduction. |
| Which substitutions work with arbitrary exterior words? | [SocketLift.lean](papers/rank-six/prefix/SocketLift.lean), [ContractedGate.lean](papers/rank-six/twoends/ContractedGate.lean) and [CorridorTransfer.lean](papers/rank-six/twoends/CorridorTransfer.lean) |
| Where do the forty remaining rows enter? | [RemainingFive.lean](papers/rank-six/sparse/RemainingFive.lean) reads both residual files in [exchange](papers/rank-six/exchange/) and checks the resulting arithmetic exclusions by kernel reduction. |
| What outputs were recorded in the source release? | The [Lean transcript](papers/rank-six/checks/lean.txt) and [enumeration transcript](papers/rank-six/checks/enumeration.txt) accompany the archived sources. |

Native reduction uses the Lean compiler and runtime. The `#print axioms` lines in the transcript indicate which surveyed declarations use it.

## Provenance

The baseline and the seventeen rank-six modules, their programs, input data and checks were taken from commit `e5a077f3a45d8e9bab1863630b3abb8fbf9022fe`, tagged `v1.26.0` in the authors' [original archive](https://doi.org/10.5281/zenodo.24744296). The complete checked-in baseline Lean source set is included here so its module names, chart layout and finite atlas can be used directly. [CubicPosaTraps](vendor/CubicPosaTraps/) is the authors' earlier package at commit `75a1108139337d4b90d46eb7ad39793850b27715`, also [archived separately](https://doi.org/10.5281/zenodo.24621624). The local copy includes its original Lean files, package files and license. This edition changes the baseline Lake configuration and manifest to use the bundled relative path. Lean is pinned to 4.19.0 and mathlib to `c44e0c8ee63ca166450922a373c7409c5d26b00b`. Neither author-owned GitHub repository is needed to build this package.

The authors' original material is licensed under [CC BY 4.0](LICENSE.md). Lean, mathlib and their upstream dependencies carry their respective licenses.
