# The Isoperimetric Problem for Seven Faces

**Alexander J. D. Russell** · [ORCID 0009-0005-1759-4460](https://orcid.org/0009-0005-1759-4460) · Version 1.0.0 · Zenodo DOI: [10.5281/zenodo.25677817](https://doi.org/10.5281/zenodo.25677817)

[Read the paper (PDF)](paper/seven.pdf) · [LaTeX source](paper/seven.tex) · [Lean 4.33.1 formalization](lean/) · [Citation metadata](ZENODO_METADATA.json)

## Main Theorem

Among all convex polyhedra with seven facets and prescribed total surface area, the unique volume maximizer up to congruence is the right regular pentagonal prism whose height equals the diameter of the incircle of its base.

This resolves the pentagonal case of Jakob Steiner's 1842 prism conjecture (Conjecture 64 I; Question 20 of *Forgotten Open Questions*) and extends the sharp isoperimetric bound and equality characterization to every seven-facet incidence type, as well as to sets of finite perimeter with at most seven outer normal directions via the Wulff inequality. We also classify the prism optima across all base polygon sizes, showing that the regular optimum persists precisely for triangular, square, and pentagonal bases.

## Proof Idea

Pairing signed lengths on adjacent triangles of the polar polytope and changing multipliers reduces the seven-facet isoperimetric problem to five explicit inequalities in three variables. A local quadratic estimate near the regular pentagonal prism together with a finite certificate of polynomial signs proves the sharp bound and uniqueness on the full unbounded domain.

## Formal Verification (Stock Lean 4.33.1)

The convex theorem and its equality case are formally verified in unmodified stock Lean `4.33.1` across the modules in `lean/` (using only the standard axioms `propext`, `Classical.choice`, and `Quot.sound`). See [lean/README.md](lean/README.md) and [lean/LICENSE-Isoperimetric](lean/LICENSE-Isoperimetric) for upstream license attribution and reproduction instructions.

## Acknowledgements and Use of Automated Tools

The author directed the investigation, formalization, and verification and takes full responsibility for the mathematical content. Large language models and automated reasoning tools were used to assist with proof search, formalization, literature checks, and drafting. The unmodified Lean 4.33.1 kernel independently checked the formal proof of the main theorem, including its equality case.

## License

Dual license: CC-BY-4.0 for the manuscript and explanatory prose; MIT (see [LICENSE-CODE.txt](LICENSE-CODE.txt)) for the author's Lean formalization and scripts (with upstream attribution in `lean/LICENSE-Isoperimetric`).
