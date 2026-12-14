# Mathematical audit

The [concordance](concordance.md) gives page and source-line references to the edition [10.5281/zenodo.24443299](https://doi.org/10.5281/zenodo.24443299). The cross-check was performed by Codex (GPT-6) for Brice Pouly. No claim of independent human review or priority is made. The article remains unchanged.

## What the proof covers

All names below belong to `SmallRoots`. The [comparison file](../Challenge.lean) reproduces the relevant definitions and 61 statements independently of the research library. The [proof file](../Solution.lean) exports their proofs. A hypothesis named `pointBound` or `cubicList` has exactly the scope shown in its statement.

| Original | Lean coverage | Boundary |
|---|---|---|
| Theorem 1.1 | `exception_lower`, `all_powers`, `large_power` and `exception_upper` | Unconditional lower bound. Upper bound with an explicit input on integral points, in terms of an integer scale. |
| Theorem 2.1 | `universal`, `slope_iff`, `denominator_constraint`, `integer_witness`, `slope_minimum` | Deterministic reductions. The two density-one estimates remain open. |
| Corollaries 2.2 and 2.3 | `shifted_minimum` including the small moduli | The normal orders and the two distributional limits remain open. |
| Lemmas 2.4 to 2.6 | `discard` proves the entire second estimate in 2.5 with explicit constants | The uniform sieve, first weighted estimate and typical-modulus estimates remain open. |
| Lemma 2.7 | `moment_identity`, `gram_crt`, `gram_le`, `gram_diagonal` and `gram_off` | Exact frequency matrix and local probabilities. The smoothed second-moment bound and its consequence remain open. |
| Lemmas 3.1 and 3.2 | `field_large`, `even_part`, `U_pair`, `plus_minus`, `U_bounds`, `quartic_gap`, `square_trace` and `odd_trace` | Proved. The height inequalities are explicit. The square equation is written before substituting the value of A. |
| Proposition 3.3 | `square_test`, `square_chain`, `square_lower`, `square_upper` | Proved by finite bounds at every integer cutoff. |
| Lemmas 4.1 and 4.2, Corollary 4.3 | Recurrence, traces and a change of variables for the cubic. Symbolic experiments below. | Polynomial and field theory, class group estimates and uniform descent remain open. |
| Proposition 4.4 | `cube_witness`, `cubic_curve`, `cubes` | Both examples are unconditional. Necessity for unbounded indices uses the complete integral-point list as an input. |
| Proposition 5.1 | `sector_fundamental`, `first_index`, `four_classes`, `finite_truncation`, `count_product`, `product_limit`, `density_odd_lower`, `natural_density`, `logarithmic_density` | Proved, including the exception at one and a numerical lower bound for the product. |
| Proposition 6.1 | `inverse_trace`, `field_bijection` and `signed_identity` | Proved. Fields are indexed by their squarefree radicands. |
| Theorem 6.2, Corollary 6.3, Theorem 6.4 and Lemma 6.5 | Arithmetic reindexing and signs only | The holomorphic comparison, continuations and Tauberian result remain open. |

## Changes worth considering for the next edition

**Rational squares.** The denominator can be kept throughout the argument without choosing a reduced fraction. For positive integers a and b the quotient a/b is a rational square exactly when the squarefree parts agree. If 3n+1 = st² the candidate is kn+1 = su² with u different from t. Cancellation modulo n gives the required congruence with t². For n = 5, `five` proves that the true minimum is 7 and the first root is 4. The squared multiplier is 9/4. The integer witness from 4 costs 51. The paper already uses this example in its checks.

For positive A, on X < n ≤ 2X, the discarded count in Lemma 2.5 is at most

$$
\left\lfloor\frac{6X+1}{A}\right\rfloor+
\left\lfloor\frac{2X}{2^{J+1}}\right\rfloor.
$$

Count the positive multiples through the injective map n ↦ 3n+1 and sum the quotient bounds over the possible square divisors larger than A². A telescoping series removes the square-root error. This gives no estimate for the weighted set left over.

**Frequency matrix.** In an odd prime power ring the only roots are 1 and −1. If h is nonzero modulo the *whole* prime power the diagonal probability is 1/2. If h and l are distinct and both nonzero there, the off-diagonal probability is 1/4. The sufficient conditions in the paper reduce modulo the prime. The stronger formulation follows by cancelling 2 alone. In particular it applies when a frequency is divisible by the prime but survives at higher precision. `moment_identity` uses the standard complex additive character, all dilations and the full set of roots including 1.

**Units of either norm.** The model uses two real conjugates with rational coordinates, each integral over ℤ, with product 1 or −1. It allows half-integral coordinates. The trace is an integral rational and thus an integer. Every such unit greater than 1 exceeds 3/2. Choose the first occupied geometric interval with ratio 3/2. Quotients of distinct units in that interval contradict the gap. This constructs a least unit and a second division argument proves generation. All uses for the paper have squarefree d > 1.

**Even and odd exponents.** Put q(n) = n(n+1)/2. A square occurs exactly when q(n) or q(3n+1) is a square. Both conditions use a single Pell sequence starting at (0,0) with successor (3n+4z+1, 2n+3z+1). The upper bound on the number of square indices is twice the integer base-five logarithm of X plus two. A lower bound is the integer base-six logarithm of 2X+1. For any odd exponent p the trace equation is also sufficient. The proof of `curve_power` puts the root in the prescribed quadratic field by expressing a power as a rational affine expression in the root. The trace x satisfies (x−1)ᵖ < 38X².

For 1 ≤ L and X ≤ 2^(L³), `exception_upper` proves E(X) ≤ 2^((C+15)L²) from `pointBound C`. This input bounds the cardinality of every finite subset of nonnegative solutions to y² = 2Dₚ(x)+5 with x ≥ 3 by 2^(Cp²), uniformly for odd primes p. For p ≥ 5 the intended route is the injection (x,y) ↦ (2x, 2^((p−1)/2)y) into Corollary 4.3. A separate constant for p = 3 is needed. The scaling discussion and conversion back to real logarithms are explanatory. The proof uses the unscaled input directly.

**The minimal sector.** At most ⌊(8X+4)/z⌋ indices survive the finite sieve but fail the full test when z ≥ 3. The four quotient bounds have numerators X, X+1, 3X+1, 3X+2. The CRT step uses period 144 times the product of p². Its base count is 56. In the positivity argument, inserting all odd composite factors can only decrease the product. Through 2k+3 the resulting lower bound telescopes to

$$
\frac7{30}\,\frac{2k+5}{2k+3}.
$$

Thus the natural and logarithmic densities are both at least 7/30. The auxiliary theorem `log_of_ordinary` handles every real sequence whose ordinary averages converge. Its proof uses a finite one-sided Abel inequality and the same inequality for the negatives.

## Independent finite checks

[The script](../scripts/experiments.py) and [the exact output](experiments.json) accompany the proofs. Python 3 and SymPy 1.14.0 were used. This reimplementation uses the released checks as specifications and computes discriminants from the explicit binomial expansion.

* For 1 ≤ n < 240 the direct scan and the denominator-aware minimum agree. The integer-root upper bound is strict in 74 cases. The script checks 1,125 CRT frequency entries, 316 lifts and 14,415 local probabilities.
* The two discriminants, monicity and irreducibility check at every odd prime up to 47. This finite calculation cannot justify the field-degree and class group statements for arbitrary primes.
* Among the first 20,000 indices the minimal sector has size 5,307. The only repeated radicand is 39,270 at 11 and 560.
* **Lean** proves `twenty_thousand` without either arithmetic input. The exceptions are 1, 2, 8, 16, 49, 288, 560, 1681, 9800 and 19040. The scan uses kernel reduction and no native computation axiom.
* **Python** extends the scan to 10⁹. It visits 3,370,971 odd prime traces using integer arithmetic and the height bound. It finds 18 square indices and two cubes, at 2 and 8. The overlap at 8 leaves 19 distinct exceptions. This larger search is separate from the formal theorem. It does not settle the unbounded problem.

## Remaining proof obligations

The most substantial gaps involve distinct mathematical inputs. The upper-bound sieve in progressions must keep an arbitrary initial point, the desired uniformity in the modulus and the weight simultaneously. The exact frequency identity is only the first step towards the real-variable smoothing and weighted convolution estimates. For the upper bound on exceptional units, a complete proof needs the degree dependence in the descent, including class and unit data and the quantitative bound for binary cubic equations. For cubes the eight nonnegative-y points in `cubicList` encode the paper’s cited [LMFDB curve 216.a1](https://www.lmfdb.org/EllipticCurve/Q/216/a/1). Checking that each listed point is on the curve would leave exhaustiveness unresolved. The analytic final section additionally requires local uniform convergence with the exceptional set removed and a Tauberian theorem with an O(1) bound over windows. Each of these gaps requires substantial additional development. No correction to an original theorem is inferred from these gaps.
