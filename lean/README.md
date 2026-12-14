# Strong dimension and generator bounds

The [paper](../paper.pdf) gives the group constructions. These files prove the following parts of Sections 8–12. The statements describe which hypotheses enter each step.

* [Directions](StrongCostDirections.lean) and [orders](StrongCostOrders.lean) prove the proportionality criterion, a two-column isolating linear combination and the valuation comparisons under the nonarchimedean order laws.
* [Coefficient field](StrongCostField.lean) proves the characteristic-p power relation and the bijectivity of reduction given a surjective map to a field of the specified degree. [Flag comparison](StrongCostFlag.lean) proves the dimension sandwich and one-step estimate from uniform truncation bounds on each projection.
* [Nilpotent quotient](StrongCostNil.lean) and [bounded cut](StrongCostCut.lean) show how a deficient invariant subspace is detected after truncation, given the tail inclusion or a surviving quotient of dimension larger than the column count. [Gap](StrongCostGap.lean) turns the resulting individual loss into a spectral gap under the weighted formula.
* [Digits](StrongCostDigits.lean), [mass](StrongCostMass.lean), [slots](StrongCostSlots.lean) and [interval](StrongCostInterval.lean) prove the base-four representation, geometric sums, overlap of intervals and explicit arithmetic of the required column counts. The matching packet masses are the inputs of the series calculation.
* [Cycle](StrongCostCycle.lean) proves distinct ordered differences and recovery of three translations. [Assembly](StrongCostAssemble.lean) and [interior grid points](StrongCostGrid.lean) prove interval coverage and uniform cost control assuming the stated single-site and two-site realizations.
* [Limit](StrongCostLimit.lean) and [transfer](StrongCostTransfer.lean) handle cutoff convergence and the error of inserting observations of sublinear length.

No file identifies the abstract realization predicate with an actual profinite subgroup. Construction of the power series rings and filtration, the specializations and Smith estimates, identification of the modules, and the group-theoretic realization of each slot remain in the paper.

## Reproduction

The toolchain is Lean 4.19.0. The Lake configuration pins mathlib to the commit for v4.19.0. From this directory, with Lean installed through elan and Python 3.10 or later, run

```sh
lake update
lake exe cache get
lake build
lake env python verify.py
```

The final command rebuilds every local module in a fresh object directory with warnings as errors, records SHA-256 hashes and checks the axioms reported for 81 declarations. The [record](verification.txt) allows only propositional extensionality, classical choice and quotient soundness. Neither a prebuilt project object nor an additional mathematical axiom is needed.

