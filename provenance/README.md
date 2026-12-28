# Contributions and lineage

Nathan M. Nichols is the named author. The source manuscript reports collaboration with ChatGPT (OpenAI) on proofs, exposition and computational checks. Codex (OpenAI) prepared this migration and the verification inventory. Formal and computational checks are documented separately from any human review.

The migration used the following immutable source revisions. These identifiers preserve the history of the work. The paper and checks can be read and built without the research checkouts.

| Source | Revision | Contribution |
| --- | --- | --- |
| Progression sieve, first-hit edition | `2665cd16a4e53f2f6d773b5ca5e6c139a068329b` | Ten TeX files and two Python scripts. Only author spelling changed in the original TeX. |
| Earlier progression sieve, Lean edition, and harmonic supplement | same snapshot | Extracted Lean declarations from the literate source, omitting TeX and print commands, and included the separate sine proofs and harmonic experiment. |
| Sieve transfer work on Erdős problem 25 | `fd1bcb24c08a635a0f2bc9098b546b6ab88235e2` | Earlier development of the first-hit moment, progression cutoff and limitations of that method. |

The publication project began at revision `85e98c0cca5f45dc8dee58820783e60a9a9ef7b5`. See [the version history](../CHANGELOG.md) for later changes.

The author must assess the history, understanding of the proofs, final attribution, rights, licensing and deposit declarations for the version under consideration. No such review is inferred from a build or an axiom report.

## Scope of the current edition

Codex shortened the manuscript at the author's request. The [earlier draft](https://github.com/nate-math/paper-hypercube-sieve/tree/5a2c03800c25f3936a340a69fd610a3e3f6c54da) and [research notes](https://github.com/nate-math/proj-hypercube-sieve/tree/main/notes/extensions) preserve the omitted results. The history below covers both editions. Consult [the current inventory](../publication.toml) for the results and formal proofs in the present paper.

## Work after the migration

Codex contributed the centered two-sample estimate, the interval weight argument, the analysis of the entire half-block profile, the coordinate-weighted restriction proof and the independent additive-shift transfer. It also wrote the corresponding revisions, checks and new Lean modules. These contributions require author review. The verification inventory identifies the exact claims checked in Lean.

The finite-product and bounded-independence application, parity substitution, explicit sandwiching polynomials and their computational checks were developed by Codex in the publication repository. The author has not yet reviewed the novelty assessment.

The uniform upper bounds in the new Lean development were derived directly from the arithmetic comparison. They use the elementary definitions of integer tests and averages in the earlier development. Neither of its two conditional analytic inputs enters the proof.

Codex formalized the prime half-block systems, replaced the two-sign weighting argument with a direct bound by the extremes, and proved prime selection using elementary Chebyshev estimates. It used those systems and the new upper estimates to prove the sequence-level range and the bounded-rank criterion. The earlier conditional proof is preserved in the migration and in all revisions through `8c604d3`.

Codex derived the coprime interval estimate and the two-sided limited-independence result using a Poisson polynomial problem. The manuscript cites antecedents on Selberg's model problem and the discrete moment problem. Codex wrote the accompanying lattice, interpolation and moment checks. These results are separate from the principal interval and range theorems in Lean.

Codex derived and formalized the separate moment thresholds at fixed rank. It also contributed the endpoint example using orthogonal labels at distinct primes.

Codex formalized the finite-product statements, the sharper moment for fair bits, the explicit multilinear polynomials, the size corollary and the parity example. In doing so it replaced the parity blowup in the proof of the moment by a finite inequality for the two generating functions.

Codex developed the ordered first-hit comparison, the second approximation for a correcting vector, the extension to interleaved tests and the modular-sum example. The useful-index argument follows the encoding of Lovett, Wu and Zhang, cited in the article.

Codex replaced the logarithmic-potential proof of the golden-ratio bound by a Charlier kernel and signed Laurent perturbations. The earlier proof is preserved at `a0806b3`. The paper distinguishes the constant-factor results from related preprints on the high-bias problem and the finite-table transition.

Codex formalized the upper bound at no successes for arbitrary finite event families and the estimate with approximate intersection probabilities. The Lean proofs use recurrences, summation by parts and a tangent inequality to obtain the same exponential bound as the written argument.

Codex formalized the arithmetic transfer of the coprime estimates, including grouping prime powers and explicit bounds throughout the finite range of parameters.

A subsequent coverage note at revision `01a6b469df5fcc2fcd0ffa558132592328748c5a` of the source research project introduced the sparse residue trees and obtained a bound with an unspecified constant in the exponent by inclusion–exclusion on bands. The first-hit manuscript was unchanged. Codex developed the stopped tensor expansion, the estimates through the linear term, the lower bounds and the tests for the publication. The bibliography includes comparisons to the work of Tenenbaum and Gorodetsky.

The same later research revision supplied the VC-dimension cutoff, the obstruction on complete families of prime products, and the fractional cover argument for individual tests. Its proofs in turn used the earlier publication snapshot at `34a9228`. Codex simplified the oscillatory estimate by sampling a subset with independent inclusions, combined the two positive results by weighting whole groups of tests and added exact checks.

The initial migration preserved the working title *A uniform sieve for arbitrary systems of congruences*. The print revision uses *The hypercube sieve for systems of congruences*, subject to author review. It follows the publication template's style guide at revision `d4f744840e132a761b640878d409ef4a5299f62f`. Codex converted the bibliography, checked the cited statements and recorded source access issues in the [literature review](../verification/literature.md).

The note on amplification at `d94982b0151130b1d1a16de028327eb8a54feb0f` in the original research project proved the single-power reduction using translated copies, a binomial threshold and separate normalization for rare hits. The earlier manuscript was unchanged. Codex replaced that argument by a random union with a geometric number of trials and comparison of the two extreme windows. This strengthens the conditional relative rate from $1/\sqrt\rho$ to $1/\rho$.

Codex formalized the amplification theorem and the three equivalent statements, using limits of finite randomizations, the grouped witness representation and explicit inequalities for window counts. This proves a reduction of the open question.

The coverage notes on decreasing events and deletion at source revision `b8a3a53839b7972f530ac1578b5fb04974b8219e` supplied an exponential relative estimate by inclusion–exclusion and the idea of applying such an estimate after fixing a class. Codex obtained the finite band inequality by expanding one band at a time, combined it with the sharper rate of the joint law and derived sharpness for decreasing events by extracting layers from Tenenbaum's estimate.
