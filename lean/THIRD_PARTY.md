# Third-party Lean code

The three modules under `Isoperimetric/` come from Jonathan Ho's [formalization of the isoperimetric inequality](https://github.com/hojonathanho/isoperimetric/tree/29768f8beeaf17295cdf3853d37da35d7e2b0a5f). The archive identifies commit `29768f8beeaf17295cdf3853d37da35d7e2b0a5f`. Its [Apache License 2.0](LICENSE-Isoperimetric) accompanies these files.

`Basic.lean` and `BrunnMinkowski.lean` are unmodified. I ported `PrekopaLeindler.lean` to Lean and Mathlib 4.33.1. The changes use the current names for set and measurability lemmas, the direct almost-everywhere restriction lemma, the integral transport lemma for a measure-preserving equivalence, and the current tactic case names. No hypothesis or conclusion of the Prékopa–Leindler or Brunn–Minkowski inequalities changed.

The imported result is the inequality for sums of sets. The three-dimensional equality argument for the polytopes used here is in `Seven/Dilation.lean`, `Seven/Slices.lean`, `Seven/Matched.lean`, `Seven/Quantiles.lean` and `Seven/Translation.lean`.

Lean and Mathlib are separate dependencies. The version files pin the toolchain and the package revisions. Their sources and object files are not redistributed here.
