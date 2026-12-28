# The isoperimetric problem for seven faces

Alexander J. D. Russell · [ORCID](https://orcid.org/0009-0005-1759-4460) · [Paper and archive](https://doi.org/10.5281/zenodo.25677817) · [Lean 4.33.1 release](https://github.com/AlexxRussell/steiner-1842-seven-faces-isoperimetric/tree/v1.0.0)

Among convex polyhedra with seven facets and fixed positive surface area, the volume maximizer is unique up to congruence. It is a **right regular pentagonal prism** whose height equals the diameter of its base incircle. If $F$ is total facet area and $V$ is volume, the sharp inequality is

$$
F^3 \ge 270\tan(\pi/5)\,V^2.
$$

## Sharpness and equality

[Challenge.lean](Challenge.lean) describes a body in Euclidean three-space by seven distinct outer unit normals and seven levels. The intersection of their closed half-spaces must be compact and have nonempty interior. Each face is translated into the orthogonal complement of its normal to measure its planar Lebesgue area. [Solution.lean](Solution.lean) establishes two statements.

* `steiner_full` proves the bound and both directions of the equality criterion. The equality formula gives a centre, two perpendicular unit vectors and a scale $r>0$. The bases are at distance $r$ on either side of the centre and the five lateral planes have equally spaced normals and distance $r$ from the centre. The inequality allows redundant planes and assumes no incidence type.
* `steiner_attainment` produces equality at every prescribed area $F>0$, with all seven planar measures positive. In particular, allowing redundancy in the bound does not enlarge the optimal value.

The first statement agrees with the [archived statement](https://github.com/AlexxRussell/steiner-1842-seven-faces-isoperimetric/blob/816c2890a82917cc6f6bda6b3e8e47ef1dd7c4a8/lean/statement.txt). Together the two results cover Theorem 1 and its fixed-area consequence in the [paper](https://github.com/AlexxRussell/steiner-1842-seven-faces-isoperimetric/blob/816c2890a82917cc6f6bda6b3e8e47ef1dd7c4a8/paper/seven.pdf). This treats the pentagonal case of [Steiner's 1842 question](https://doi.org/10.1515/crll.1842.24.189) and the seven-face question in [*Forgotten open questions*, 20(1)](https://hexagonmath.org/pdf/2612.07480v1#page=42). The separate arguments about sets of finite perimeter and prisms with other base sizes are outside the two statements.

## Proof map

[Surface](PrismProofs/Seven/Surface.lean) identifies the sum of planar areas with inner Minkowski content. [Reduction](PrismProofs/Seven/Reduction.lean) compares the body with its circumscribed companion. [TenTriangles](PrismProofs/Seven/TenTriangles.lean) and [Volume](PrismProofs/Seven/Volume.lean) organize the geometric inequalities on the polar. The [subdivision proof](PrismProofs/Seven/Cert/Tree.lean), [arithmetic certificates](PrismProofs/Seven/Cert/Coverage.lean) and [local analysis](PrismProofs/Seven/Near/Finish.lean) establish the needed estimates in Lean. [SevenFaces](PrismProofs/Seven/SevenFaces.lean) assembles the bound, rigidity and attainment. The theorem takes no certificate or numerical premise.

The [third-party notice](THIRD_PARTY.md) identifies Jonathan Ho's Brunn–Minkowski development and the three adapted files under the [Apache License 2.0](licenses/Apache-2.0.txt).

## Verification

With Elan, Git and bubblewrap on Linux, use the committed Lean 4.37.1 toolchain and Lake manifest from the project root.

```sh
lake exe cache get
lake build
lake comparator --config comparator.json
```

Only the isolated Challenge contains placeholders, one per question. The Solution imports its proof library independently and prints each theorem's axioms. [Comparator](comparator.json) permits only `propext`, `Classical.choice` and `Quot.sound`. The [GitHub workflow](.github/workflows/palomar.yml) runs the full Palomar mechanical preflight on pushes to `palomar`.

[formalization.yaml](formalization.yaml) records the scope, sources, automated assistance and review. My Lean code is distributed under the [MIT License](LICENSE). The archived paper retains its original licence.
