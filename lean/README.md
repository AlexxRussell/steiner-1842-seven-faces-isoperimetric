# Seven faces in Lean 4.33.1

[Verify.lean](Verify.lean) is the shortest way to inspect the result. Its theorem `steiner_full` is stated directly in Mathlib terms. The norm, inner product, Lebesgue measures, trigonometric functions and cross product are those of Euclidean three-space.

## What to check first

The data are seven distinct outer unit normals and seven real levels. The intersection of their closed half-spaces must be compact with nonempty interior. Its volume is three-dimensional Lebesgue measure. The area is a sum of two-dimensional Lebesgue measures. Each term translates the corresponding plane to the orthogonal complement of its normal. No auxiliary bound, combinatorial assumption or regularity hypothesis is required. Redundant inequalities are allowed. The displayed formula for equality puts the two base planes at opposite distances r from the centre and the five lateral planes at distance r in equally spaced directions.

[Seven/SevenFaces.lean](Seven/SevenFaces.lean) also proves attainment at every prescribed positive area and volume. The theorem `Seven.steiner_seven_facets` requires seven genuine facets, each with positive planar area. [Seven/Surface.lean](Seven/Surface.lean) identifies the intrinsic layer limit used in the optimizer statements with the sum of planar areas. The last corollary in the paper, about sets of finite perimeter, is a separate deduction using the Wulff inequality.

## How to reproduce

Use the official Lean toolchain in [lean-toolchain](lean-toolchain), Git, Lake and Python 3.10 or later. In this directory, install the pinned toolchain with Elan if necessary and run

```sh
elan toolchain install leanprover/lean4:v4.33.1
lake exe cache get
python3 -B check.py
```

The cache command fetches external dependencies. The project modules are compiled from source. With matching, already built packages one can also run offline

```sh
python3 -B check.py --packages /path/to/.lake/packages
```

The second command uses the indicated directory only for dependencies. The script checks the toolchain version, Git revisions of package checkouts, the complete source manifest and the separately stored statement. It builds in a new temporary directory. It uses Lean's warning-as-error setting, checks eight axiom reports, binds the result to [statement.txt](statement.txt) in an independent module, and runs Lean's checker on every module. Two further replays start from empty environments, once for the main module and once for the independent binding. This is a kernel replay in the same stock toolchain. The only allowed axioms are `propext`, `Classical.choice` and `Quot.sound`.

Use `python3 -B check.py --quick` for compilation, statement and axiom checks alone. For interactive work, `lake build Verify` builds the proof in the usual Lake directory. Neither path requires running the Python certificate generator. No precompiled project files are included.

## Map of the proof

* [Erosion](Seven/Erosion.lean), [Reduction](Seven/Reduction.lean) and [Surface](Seven/Surface.lean) compare an arbitrary body with its circumscribed companion. [Slices](Seven/Slices.lean) through [Translation](Seven/Translation.lean) prove the equality implication by matching one-dimensional distributions. See [THIRD_PARTY.md](THIRD_PARTY.md) for the underlying Brunn–Minkowski inequality.
* [Perturb](Seven/Perturb.lean), [SweepCount](Seven/SweepCount.lean) and [TenTriangles](Seven/TenTriangles.lean) count labelled corners without assuming simple vertices. [Angles](Seven/Angles.lean), [Pieces](Seven/Pieces.lean) and [Volume](Seven/Volume.lean) connect the combinatorics to genuine Euclidean quantities.
* [Cert/Tree](Seven/Cert/Tree.lean) proves that accepted subdivisions suffice. [Cert/Analytic](Seven/Cert/Analytic.lean) supplies its hypotheses. [Cert/Coverage](Seven/Cert/Coverage.lean) joins all the arithmetic obligations. [Near/Finish](Seven/Near/Finish.lean) treats the neighbourhood where a strict comparison would be false. [Complete](Seven/Complete.lean) combines them into the unconditional local bounds.
* [Bound](Seven/Bound.lean), [Rigidity](Seven/Rigidity.lean) and [Theorem](Seven/Theorem.lean) combine the local and geometric arguments. [Optimal](Seven/Optimal.lean) handles rescaling and [Facets](Seven/Facets.lean) proves attainment with seven positive-area faces. The final theorems have no certificate premise.

All authored and ported Lean sources reachable from the top module appear in [sources.json](sources.json). To check an extracted archive, run `shasum -a 256 -c SHA256SUMS` from its top directory.
