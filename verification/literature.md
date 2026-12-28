# Scope of the literature comparison

Checked 27–28 December 2026. The links and publication details for cited work are in [references.bib](../paper/references.bib). The comparisons below use the numbered versions there. They record a search and a review of statements, not a guarantee of priority. Related results may use different terminology. Nothing in the main upper or lower bound depends on accepting an unrefereed claim in another paper.

## The arithmetic question

Helfgott's [question](https://mathoverflow.net/questions/364968) concerns useful upper bounds beyond the prime-modulus sieve. A bound in terms of the true periodic density answers only the interval-comparison part of that question. Computing or estimating the density can remain very difficult. For example, changing a forbidden class to an incompatible one can change the density without changing any local size.

* Ruzsa, *On the small sieve II*, Theorems I and II, minimizes the number left in an initial segment under a budget on the reciprocal sum of the excluded divisors. Theorem III concerns covering costs. This is an extremal problem and uses the zero residues.
* Sárközy, *A note on the arithmetic form of the large sieve*, Section 4, pp. 85–87, bounds a sum of variances for a set of integers distributed across moduli. The hypotheses in (i)–(iv) prescribe families such as powers of primes and almost primes with conditions on the factors. The two-sided comparison here concerns the measure of a union for a given assignment of residues.
* Montgomery and Vaughan, *Hilbert's inequality*, Theorem 1, formula (1.2), bounds the cosecant form for points separated modulo one. Applying this to the two endpoints gives the spacing bound. The article proves an elementary version with an absolute constant. The ability to use only denominators rather smaller than the square root of the interval length in a general quadratic comparison is an important cost of the argument.


The strongest arithmetic novelty suggested by this search is a uniform two-sided comparison relative to the periodic measure of the union, for arbitrary noncoprime exclusions. The lower construction tests the scale where even prime exclusions obstruct all simultaneous power savings.

## Boolean restrictions and interpolation

* O'Donnell, *Analysis of Boolean Functions*, updated edition, Section 4.4, discusses Håstad's switching lemma and spectral concentration for DNFs. The restriction count uses the encoding of Lovett, Wu and Zhang, preprint v2, Algorithm 1, to recover the first successful test.
* Bazzi proves polylogarithmic independence suffices for DNFs. Razborov's Lemma 6, Theorem 7 and the final remark recording Wigderson's observation give the antecedents of a supported approximation and a deterministic first-hit sum. In particular Theorem 7 pays a factor equal to the square of the number of terms. The new part is the weighted Hilbert-valued restriction estimate and using two different consequences of a witnessing class to bound the pointwise error by squares with a small total mean.
* Wigderson and Yehudayoff, p. 36, footnote 4, isolate a word with few coordinates by taking minority sides. In the interpolation argument the masses may be complex. A minority side is taken only if it retains enough absolute mass. Duality converts the resulting moment bound into a coefficient estimate.

## Source access and link checks

The [comparison for the longer draft](https://github.com/nate-math/paper-hypercube-sieve/blob/5a2c03800c25f3936a340a69fd610a3e3f6c54da/verification/literature.md) records the original source checks on 27–28 December 2026. The nine entries cited here retain their bibliographic data and links.

* **Razborov** — [original author's file](https://people.cs.uchicago.edu/~razborov/files/bazzi.pdf) failed certificate verification here. The [9 August 2017 capture](https://web.archive.org/web/20170809005143id_/http://people.cs.uchicago.edu/~razborov/files/bazzi.pdf) returned a PDF. Lemma 6, Theorem 7 and the final remark were checked there.
* DOI redirects for **Bazzi, Razborov and LWZ** returned browser challenges on command-line access. **WY** and **MV** redirected to unavailable HTTP pages. **Ruzsa** used another HTML redirect. The original check used preprints, authors' copies or published text, including the SIAM record and Razborov's restatement for Bazzi.

Recheck destinations at release, particularly publisher redirects and versions of recent preprints. A revision of a preprint need not preserve the numbering or the claims of the version cited.
