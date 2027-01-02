# Version history

## Unreleased

### Repository license and proof history

- Applied Apache 2.0 to the entire repository, including the manuscript and original figures.
- Linked the earlier conditional range proof in `lean/formalization.yaml` and identified the two hypotheses removed in the current proof. The statements and Lean proofs are unchanged.

### Reading editions

- Declared the article in `publications.toml` and added `make readers` to build and verify the PDF, offline HTML and EPUB from the same LaTeX source.
- Numbered results and equations consecutively throughout the paper so the reader's outline and cross-references match the PDF. Preserved the bibliography links and adjusted displays for conversion and small screens. The mathematical statements are unchanged.

### Palomar preparation

- Added independent statements for the interval bound, the range theorem and the fixed-rank criterion. The solution imports their original proofs.
- Used the elementary remainder inequalities directly in the definition of the hit indicator so its bound proof is independent of the Lean module name.
- Moved the full software license to the repository root and the scope notice to `NOTICE.md`. That layout change preserved the terms and archive paths at the time.

### Interval sieve edition

- Focused the abstract, introduction and nine sections on interval discrepancy, the VC-dimension extension, the sharp range and the single-power reduction. The unrestricted subpower question remains open.
- Kept the sparse-residue, weighted-test and graph examples and the one-frequency lower bounds with their parity variant.
- Moved the full discrepancy profile, small-density and digit-cycle applications, and former Sections 10–14 to [research notes](https://github.com/nate-math/proj-hypercube-sieve/tree/main/notes/extensions). The [longer draft](https://github.com/nate-math/paper-hypercube-sieve/tree/5a2c03800c25f3936a340a69fd610a3e3f6c54da) fixes the original numbering.
- Narrowed the Lean project, claim inventory, bibliography and ancillary scripts to the retained results. The entries below describe the history of the longer draft.

### Migration, 27 December 2026

- Imported the first-hit manuscript without mathematical edits. Standardized the author name.
- Brought in the earlier conditional range proof and separate sine estimates under Lean 4.36.0. The editable article and Lean sources are independent.
- Added the two original consistency checks and the numerical several-harmonic check. Distinguished their scope from the written and formal proofs.

### First review and comparison

- Centered the comparison at the periodic hit probability. The two signs now follow from one identity. A direct estimate with translated upper and lower interval weights removes the logarithm from the spacing cost. The free-cutoff estimate has leading term \(T^2 pF/X\).
- Checked the pointwise and centered identities and the finite two-sample inequality in Lean. Added a [mathematical review](verification/review.md) and the exact scope of the new proof.
- Made the cache step usable on CI runners without Make. Added the finite checks to the manuscript job.

### Half-block discrepancy profile

- Proved a uniform approximation of \((X/M)(F_I-F)\) by its first harmonic with remainder \(O((3\pi)^{-k})\). The proof uses pairwise coprimality to control frequencies up to \(100^k\), then Parseval.
- For every length through half a period the relative loss in the two-sided lower bound improves from \(O(k^{-2})\) to \(O(3^{-k})\). Large primes and half-period windows show the leading constant is sharp for this family. This does not establish the optimal rate among all systems.

### Coordinate weights and a finite order transfer

- Generalized the restriction estimate to arbitrary acceptance sets and bit weights with a multiplicative budget. Formalized the complete face-sum inequality in Lean, including the construction of the first accepting index, the recursion and both factors in the cost of a failure.
- Replaced the block-size limit with one independent additive shift per prime-power level. Retained the equivalent digit-tree argument. Added an exact comparison on the same systems.

### Fourier order in Lean

- Proved cyclic Fourier inversion and Parseval, the exact average of mixed differences, the divisibility and logarithmic cost identities, the first-hit moment and the squared spectral tail. The proof handles arbitrary periodic tests and complex Hilbert-space labels.

### Bounded independence

- Constructed upper and lower polynomials for width-limited unions of events under arbitrary finite product laws. On uniform bits parity substitution doubles the moment exponent. For DNF formulas with fixed error the sufficient independence order is now logarithmic in size times the square of its iterated logarithm.
- Added pointwise exact checks of the polynomials, a parity lower bound, comparisons with the statements of Razborov, Tal and Alekseev et al., and the additional sources to both archive manifests.

### Smooth cutoff

- Proved the factorization in Lean using harmonic running averages, a telescoping identity on chains, and the exact logarithm of the restricted character order. Simplified the weights to depend on the row scale alone. The normalized column norm is at most two under the sufficient condition $32 H_r^2\log Y\le\delta^2\log Q$.

### Finite interval comparison

- Proved the restriction and support properties, polynomial estimates and elementary spacing bounds in Lean. The comparison allows repeated residues in a sample, so intervals may exceed the period. Added the explicit finite estimate to the paper.
- Proved the arithmetic estimate with the smooth factors directly, independently of the two earlier range inputs.

### Uniform interval theorem in Lean

- Proved the exponential estimate for every rate below half the bracketed threshold, including 0.148, and deduced the unrestricted sufficient condition and fixed-power corollary. The same constant works for all starts, test lists, ranks and scales.
- Connected finite sets of forbidden residues to the cyclic estimates, including negative starts, arbitrary positive common periods and unused moduli.
- Checked the separate free-cutoff bound in Lean, charging only distinct moduli.

### Prime lower bounds

- Replaced the phase choice in the two-sign proof with a bound by the two extremes. Proved the exact CRT factorization and the corresponding estimates on actual integer windows in Lean.
- Extended the elementary prime construction to $Y\ge(3/2)\log X$ with the same asymptotic factor count. Formalized the selection using Chebyshev estimates. The optional prime number theorem variant is in prose.

### Unconditional range theorem

- Proved both all-powers equivalences, the divergence results, positive lower limits and the bounded-rank criterion in Lean for the actual suprema.
- Replaced the old conditional range argument with the same integer-window conclusion without either mathematical input. Retained the elementary definitions and examples in Tests.lean. The complete migration remains available at `b620764`.

### Coprime systems and limited independence

- Proved a uniform estimate for the probability of no successes under limited independence. The golden ratio gives the sharp exponential rate for both signs, up to polynomial factors. Added exact finite tests of the polynomial and moment arguments.
- Transferred the bound to pairwise coprime tests and systems of prime powers, with relative error for rare survivors down to the stated half-logarithmic threshold. No claim of optimality on integer intervals is made.

### Larger exponents for each fixed rank

- Grouped levels by prime and used the exact cost of a grouped restriction. Derived the optimal continuation budget with a given number of groups. Every fixed rank gives a strictly larger exponent than the common bound. The graph example now allows 0.215.
- Formalized the submultiplicative charge estimate, grouped transfer, threshold comparisons and interval result for ordinary residue sets. Added an endpoint obstruction for the vector moment on prime moduli.

### Product laws and DNF verification

- Replaced the replication limit for fair bits by a direct comparison of increments of powers.
- Verified the product and Boolean results from explicit probability laws in Lean, including the two pointwise polynomials, uniformity on prescribed bit patterns, the size reduction, error parameters and conditioning on odd total parity.

### Which test hits first

- Bounded total variation of the ordered first-hit index on integers and on fair bits. On bits the order of independence still depends only on the width and the desired relative accuracy. Added explicit pointwise polynomials and exact finite checks of the second approximation.
- Extended the golden-ratio estimate to interleaved tests at prime powers and to the first-hit index for tests in disjoint blocks. Proved sharpness up to polynomial factors for uniform finite alphabets by hiding each rare event in a modular sum.

### Sharp absolute and relative errors

- Removed polynomial losses in both directions from the golden-ratio bound. Used a shifted Charlier kernel for the upper bound and a Laurent series for a perturbation of either sign. Added exact checks for these methods.
- Obtained constant-factor bounds on both relative discrepancies through the cube-root transition and a sharper sufficient condition for rare survivors on intervals. Recorded the prior transition and moderate-deviation results of Chen and separated them from the new estimates away from the transition.

### Golden-ratio upper bound in Lean

- Proved orthogonality of the Charlier polynomials, constructed the kernel and the polynomial bounds, and estimated their gap uniformly. The proof handles the endpoint with no initial zeros.
- Constructed the conditional count distributions and their moments, including thinning. Proved the relative hit error for arbitrary finite events with matching intersections through order $k$. No hypothesis about a Poisson estimate or a polynomial approximation enters the final theorem.

### Coprime coordinates and rare survivors

- Gave a finite form in terms of $\log X/(\log Y+6)$ and an explicit exponent in the estimate relative to the survivor probability.
- Proved both interval bounds in Lean for arbitrary translated windows and every positive common period, including repeated prime powers, degenerate tests and small parameters.

### Sparse residue trees

- Added a separate proof for the joint law of the deepest local matches. The result covers simultaneous valuations of several translates and all divisor exclusions.
- Gave a finite version with a sum of errors on prescribed local vertices, proved sharpness of the exponent through its linear term under exact matching, and bounded actual interval discrepancies from below by counting small atoms.
- Added exact checks of stopped branches, integer translates and both signed laws.

### Beyond bounded prime rank

- Replaced the rank in the threshold by the VC dimension of prime-power supports, allowing enlargement of witnessing moduli and giving the corresponding improvement for finite products.
- Combined sparse traces with fractional covers by groups. The estimate can apply even when the full family shatters arbitrarily many levels.
- Included a lower bound on the uniform factorization cost and separated this obstruction from the unresolved discrepancy question.

### Print edition and reference check, 28 December 2026

- Adopted *The hypercube sieve for systems of congruences* as a working title. Updated the abstract, citation metadata, printed title and running head.
- Adopted the standard AMS layout and BibTeX in the updated publication template. The source inventory and CI use the same bibliography. Corrected publication details, distinguished cited preprints from published versions, and linked the checked archived author copies where necessary.
- Added a [literature comparison](verification/literature.md), including the overlap at the transition, the scope of the DNF comparison and source access notes.

### Amplification, 28 December 2026

- Reduced subpower convergence to ruling out discrepancy arbitrarily close to one at one fixed power. A quantitative converse would give relative hit error of order $1/\rho$. This is an equivalence. Sufficiency for unrestricted moduli remains open.
- Used a geometric number of intersections of translates for a sharper threshold. Added exact checks of the shift distribution, intersections and success probability.

- Verified the amplification inequality in Lean for sufficiently large ratios. Proved all three equivalences for the actual supremum and arbitrary sequences of lengths and modulus bounds.

### Relative error for decreasing events

- Proved a finite estimate with a different depth budget in each band. Combined it with the stopped expansion to retain the full exponential rate even relative to a rare decreasing event. Added the small-prime depth condition and an example that shows its purpose.
- Applied this to individual first-hit probabilities after restricting to a progression. For arbitrary lists of divisors the estimate holds relative to the probability of any collection of outcomes.
- Derived sharpness of the linear term in the exponent for decreasing events on initial intervals using Tenenbaum's formula and a decomposition by total valuation. Added checks on branching trees with exact and approximate reach probabilities.
