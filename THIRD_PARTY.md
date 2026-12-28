# Third-party Lean code

[Basic](PrismProofs/Isoperimetric/Basic.lean), [PrekopaLeindler](PrismProofs/Isoperimetric/PrekopaLeindler.lean) and [BrunnMinkowski](PrismProofs/Isoperimetric/BrunnMinkowski.lean) are adapted from Jonathan Ho's [formalization of the isoperimetric inequality](https://github.com/hojonathanho/isoperimetric/tree/29768f8beeaf17295cdf3853d37da35d7e2b0a5f). The three files retain the [Apache License 2.0](licenses/Apache-2.0.txt).

The [4.33.1 adaptation](https://github.com/AlexxRussell/steiner-1842-seven-faces-isoperimetric/blob/0866f9fe5baf57596079b34670acf36d42542c9d/lean/THIRD_PARTY.md) updated the Prékopa–Leindler proof for changes to set and measurability lemmas, almost-everywhere restriction, integral transport and tactic case names. The 4.37.1 port makes the declarations public in Lean's module system and relocates imports under `PrismProofs`. In the Prékopa–Leindler proof I also updated the measurability lemma and the induction case names.

The imported development supplies the Brunn–Minkowski inequality for sums of sets. The equality argument for the three-dimensional polyhedra is developed separately in [Dilation](PrismProofs/Seven/Dilation.lean), [Slices](PrismProofs/Seven/Slices.lean), [Matched](PrismProofs/Seven/Matched.lean), [Quantiles](PrismProofs/Seven/Quantiles.lean) and [Translation](PrismProofs/Seven/Translation.lean).
