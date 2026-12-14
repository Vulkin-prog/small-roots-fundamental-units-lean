# Small roots of split quadratic congruences and fundamental units in a quartic family

This is a **partial formalization** of Brice Pouly’s [article](https://doi.org/10.5281/zenodo.24443299) in Lean 4.37.0-rc2. It targets one Palomar record. Nothing has been submitted to the registry.

The proofs give the exact square and odd-power tests for the full quadratic order, the list of all exceptional indices through 20,000, the density and fundamentality theorem for the minimal square part, and the signed trace parametrization. The other branch of the paper includes an exact Fourier identity for split roots and a denominator-aware minimum.

The unbounded cube theorem and the exceptional-set upper bound have **explicit hypotheses on integral points**. The density-one small-root estimates, the descent and the complex analytic results remain open. See the [mathematical audit](docs/findings.md) for proof boundaries, improvements and experiments. The [concordance](docs/concordance.md) maps all 21 source statements to their PDF pages and TeX lines.

## Verification

Run the following from the project root with the pinned Lean toolchain and Mathlib cache available.

```sh
lake build
python3 scripts/axioms.py
lake comparator --paranoid --json
python3 scripts/check_sources.py
python3 scripts/experiments.py
```

The comparator requires its external checkers and Bubblewrap. The experiment requires SymPy 1.14.0. The source verifier also accepts a directory containing the [archived files](docs/source.json).

* [Challenge](Challenge.lean) contains the independent statements. Its 61 intentional statement holes are listed in [the comparator configuration](comparator.json).
* [Solution](Solution.lean) imports the [proof library](SmallRoots). [The axiom inventory](docs/axioms.json) covers all 316 named declarations across these two proof components.
* [Local validation](docs/validation.json), [comparator report](docs/comparator-report.json) and [local Verso rendering](docs/rendering.json) document the tested configuration. The Palomar service performs its own checks.

The original paper retains [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The software is under [Apache-2.0](LICENSE). See [NOTICE](NOTICE), [code provenance](docs/reuse.json) and [the metadata](formalization.yaml) for authorship and AI assistance.
