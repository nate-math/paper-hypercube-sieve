# Mathematical review

This is an AI-assisted reconstruction of the arguments in the migration at `b620764`. It records the reasoning checked and remaining limitations. It is separate from peer review and from the declaration audit.

## First pass

- **Test lists.** Repetition and the order of the list can change labels. Neither changes the union. The empty union has zero discrepancy. A nonempty test contributes a whole residue class, so the hit probability is at least \(1/Y\). The case of modulus 1 and an empty list do not require a division by a vanishing period.
- **Weighted restrictions.** For a fixed set of free coordinates, Parseval on the other coordinates sums the masses of the supersets. The normalized coefficient of a nonterminal group is the signed average over all \(2^b\) assignments. The successful assignment makes the residual function constant, so its full coefficient on the nonempty remainder vanishes. Cauchy–Schwarz gives \((2^b-1)/4^b\). Encoding the failed choice contributes another \(2^b-1\), independently of that inequality. Terminal groups have a different charge. Recovery works even for repeated terms because a previous failed term has a fixed or restored disagreement. The filled string certifies a hit even if that label is zero. The exact enumerator also checks restrictions with more than one continuation.
- **Tree transfer.** Conditioning is on a shared *input* prefix. Even after an accidental digit match, paths that have split use independent node labels. An order \(\ell^a\) character has zero average on each lift of a prefix of length less than \(a\). Two descending characters are orthogonal unless equal. Agreement on the union of required bit blocks therefore gives the stated diagonal covariance. The limit in the block scale is only for fixed period and fixed \(Y\), so there is no interchange of a limit with a supremum.
- **Cutoff.** The intersection of the row and column divisor sets is the complete divisor set of the gcd. After Möbius inversion, the difference for a prime power takes a single step of size \(\log \ell/\log Q\). Its possible exponents enter the divisor sum with multiplicity \(v_\ell\). No differentiability at a knot of the uniform convolutions is needed. The sum of widths equals the transition interval, with no atoms at either end. The support bound follows from \(a\le h\le Y\) in a nonzero summand. On restriction, coincident frequencies acquire the same multiplier, which is one at zero.
- **Squared errors.** A first-hit indicator vanishes on every class outside its test. The preserving operator consequently gives support of its smoothing on the hit set. A different use of preservation, now on the whole union at any hit, gives the unit-ball witness. Both claims are pointwise. The polynomial envelope controls the square on the interval without asserting that the interval has the full-period Fourier tail. The original proof works. Centering at the hit mean and averaging translated interval indicators simplify and strengthen it. The small-length case of the lower weight may use the empty interval.
- **Quantifiers.** Choose the moment, exponent and smoothing parameters before the threshold. Absorb bounded \(Y\) by the period of all moduli up to the fixed bound and \(p\ge1/Y\) when needed. In the sparse-list argument the additional \(\log^2(1+\rho)\) is absorbed for large \(\rho\), uniformly in the other variables. In the rare-survivor corollary the rate of the assumed density asymptotic can depend on the family. Uniformity is over the interval. No density estimate for an actual cycle family is inferred.
- **Lower bounds.** The CRT variables use the multiples \((M/q_i)j_i\), without an inverse in the phase. Translating the input by a window offset contributes the positive phase. The weights are nonnegative with mean one for every degree less than the period, including if some local factors have zero frequency. For such factors use the counting bound. In the original several-harmonic estimate \(2^{1/4}\pi/4<1\). Prime selection is uniform since \(Y\ge3\log X\) forces \(Y\to\infty\) and leaves a fixed margin between the asymptotic supply and demand.

## Boundaries of the argument

The cutoff lower bounds for uniform matrix factorizations allow the masks to depend on the rows. The related maximal lower bounds still use arbitrary test functions even when only genuine hits are allowed. On a witnessing class the smoothed union itself equals one. Thus those constructions do not supply counterexamples to the unrestricted discrepancy conjecture. An exponential multiplier without compact support has no finite order bound to which the interval spacing argument applies. Truncating it in the original order can separate frequencies that must cancel on a witnessing class.

The original range proof in Lean uses the two additional mathematical inputs described in [the verification notes](README.md). The replacement constructs both upper and lower bounds and proves the same integer-window statement without those inputs. See [the claim inventory](../publication.toml) for their current status.

## New half-block profile

The normalized Fourier coefficient at an arbitrary frequency has modulus given by a product of local geometric sums. Only nonzero local frequencies admit the sine bound. The exceptional-product argument includes zero frequencies among the exceptional moduli. At frequencies 2 and 4 only finitely many small moduli need the counting bound. The product is still bounded by a fixed exponential divided by a factorial. At frequency 3 the sum of reciprocal squares of the distinct moduli stays bounded, so the product of the sine corrections is bounded by an absolute constant. Above frequency \(100^k\) Parseval controls the tail with the factor \(1/r\) from the unnormalized window. That factor is essential. The estimate for short lengths uses exact averaging of adjoining windows, which avoids dividing the error by an arbitrarily small \(X/M\).

## Coprime test systems and limited independence

The event of no successes is preserved by the Poisson construction before thinning, and implies a zero count after thinning. This implication is only used for the upper polynomial. For the lower polynomial after thinning the proof uses zero. Independence of the auxiliary randomness is needed even when the input variables have limited independence. Zero marginal probabilities can be handled by assigning a constant zero count, with no conditioning on a null event.

In the earlier proof at `a0806b3`, the measure of roots has density at most one. The quantile spacing then excludes repeated nodes. Adjacent pairs make the polynomial nonnegative on the integers, and the initial stretch of density one covers the entire portion where the logarithmic potential exceeds its plateau. For the lower bound the nodes are unpaired and the reversed potential inequality holds at all of them. Omitting the factor at an interpolation node costs a logarithmic error in the regularized sum. At zero the separate binomial mass costs at most the same exponential rate as the other nodes.

Matching nonnegative products up to an error for intervals needs a coefficient bound, in addition to a bound under the model law. In the binomial basis only terms of positive degree contribute to this error. Summing their absolute contributions preserves the hit factor even as the total mean tends to zero. The real exponential rate for the extremal probability problem does not establish a matching lower bound for interval discrepancies.

## Fixed rank

The charge estimate holds for any face weights with value one on the empty face and submultiplicativity on disjoint unions. When selecting one level per prime, a face with a repeated prime is assigned zero, even if the repetition crosses the split into two groups. The grouped weight of a character is exactly the same power of its order as in the original transfer. In particular this improves the estimate when a modulus has high prime powers. The endpoint example at rank one uses orthogonal labels and arbitrarily large dimension. It concerns uniformity in the label dimension.

## Product extension

The finite-product proof uses two independent copies of the input. Coordinate swaps preserve the joint law regardless of the alphabet sizes. Keeping all the coordinates of a test preserves a constant on its fiber, even though the value may vary on other fibers. The lower approximation vanishes on misses. The upper approximation bounds the remaining squared error pointwise. Both degrees are at most k, including for odd k.

On fair bits a nonconstant component reverses sign when one of its active bits is flipped. This allows a stronger weight. The original parity blowup argument gives the same factor of two. A direct inequality for the sum of two costs removes that limiting operation. The parity lower example has a different purpose and remains in the paper.

## First-hit law

The earlier and later tests in the identity for ordered indices have different roles. At the evaluation point the earlier tests fail, whereas the later first-hit indicators vanish everywhere on the current witnessing class. Ordering the tests by blocks retains this distinction at every depth. In the bound for the approximation to the correcting label, the row is multiplied by the indicator of a marked index. Consequently the new label still vanishes throughout every gap. The second approximation would need a different tree if this support property were dropped.

The useful-index step only omits an event of small probability under the reference law. It never assumes that the omitted event has small mass under the other law. The two retained lower polynomials refer to first hits in the original list, including all unmarked tests. This distinction is necessary when omitted tests precede retained ones.

## Sharp golden-ratio estimate

The proof at `a0806b3` lost powers of the degree in the potential estimate. The shifted Charlier argument gives constant factors. The lower polynomial has factor $1-n/(\ell+1)$, permissible because the first $\ell$ positive integers are roots. The full sum of squared normalized Charlier values is needed near the transition. Keeping only the final index in that sum can lose a growing factor. At $\ell=0$ the maximum in the integral is at the endpoint and a right-hand interval of length $\sqrt d$ still gives the required estimate.

The Laurent series is on an annulus containing the circles used for coefficient extraction. Multiplication by $\exp(-\lambda/z)$ annihilates the nonnegative powers below $k+1$. Alternating signs convert this to the Poisson identities. The amplitude cuts off the two turning points and has size comparable to $\sqrt s$ on the positive saddle. Both signs preserve positivity. Mixing with a small Poisson component before moving to finite supports ensures that the moment corrections do not create negative probabilities.

For the finite diagnostic let $m$ be the number of bits, $a=p/(1-p)$, $d=k+1$ and $n=m-k$. Multiply $z^d(1-z^2)(1-az)^n/(1-a/z)^n$ by $(1-a/z)^{m-j}$ for $0\le j\le k$. Its lowest possible power is $d-(k-j)=j+1$. Thus the alternating coefficients give zero signed binomial factorial moments through order $k$. This checks the finite analog without an oscillatory numerical quadrature.

The recent finite-table analysis by Chen covers the cube-root regime and gives strictly more information there. The article identifies which parts overlap. Our upper and lower bounds are uniform farther from the transition and give the absolute worst-case scale up to constant factors.

## Sparse records

The branch cut moves toward the full level as primes decrease. The step crossing it has size at most $\log Y$ because the remaining descendants at a prime are kept together. This includes the case where several higher marked residues share the same ancestor. Indexing by a single vertex per prime prevents counting one product more than once. The residual terms can depend on all the smaller primes and require a bound by both probabilities, hence the additional stopped sum.

On short completed branches the error $1/X$ gains $Y^{-s(1-t)}$ after multiplication by $d^{1-t}$. This reserve absorbs the small-prime reciprocal sum. On stopped branches the gap of consecutive boundaries gives the corresponding gain. Merely summing all mixed differences in absolute value up to $X$ would incur a factor exponential in $s\log\log Y$ that is unacceptable when $Y$ is very large.

In the lower bound a record of positive mass below $1/(2X)$ can be compared directly with the interval lattice of probabilities. This argument controls total variation over all record events. The signed perturbations in the abstract lower bound have exact low marginals. They do not describe the joint law of any particular interval. In particular neither argument gives the proposed sharp discrepancy exponent for unrestricted unions of residue tests.

## VC dimension, covers and the cutoff obstruction

One may enlarge a witnessing modulus only in the cutoff. The moment uses the actual tests. In particular the enlargement exponent does not divide the exponential discrepancy rate. Interpolation uses the trace on the realized sample, so its coefficients may depend on the entire sample. Conditional on a monomial's support being included, each remaining inclusion is still independent. The resulting exponential factor for the support itself is charged to the column norm, whose logarithm is bounded by the total column weight times an absolute constant. Hence rare samples need no exceptional-set argument.

For a cover by groups, randomize the group order with one common clock per group and keep the internal order fixed. The exponential argument bounds the event of winning anywhere on a face, rather than just the chance at a specified corner. Both the scalar and vector versions of the resulting moment are needed. For the envelope, the vector built for group $g$ uses all Fourier coefficients of $U_g(1-P)$. Taking the high frequencies alone would not give the stated pointwise identity.

The cutoff obstruction takes the number of primes to infinity with the rank and cutoff exponent fixed. The order of limits is important for the independent-index coupling. The estimate applies even if only the trivial character is required to be fixed globally. It does not apply to the weighted group argument as a single matrix factorization. That argument uses actual group hits after applying the separate operators.

## Amplification

The random number of trials is almost surely finite. There is no upper bound on the number of tests in the target problem, and distributing an intersection uses at most one congruence class per compatible tuple. The first stage compares two windows of the same random system. Taking their signed difference before fixing the shifts is important. The periodic mean of this realization can then be anywhere between zero and one. One of the two windows differs from it by at least half the gap. Uniformity of the spectral moment in the resulting list length is essential for the second stage.

The normalization uses the largest original window density, which is at least $1/Y$ for a nonempty system. Thus an additive sliding error of $X^{-1/3}$ remains negligible after normalization. The second stage uses only absolute accuracy. A geometric number of intersections gives the success function $x^m/(x^m+t^m)$ with no integer threshold rounding. In particular the exponent depends linearly on the gap. A fixed-power gap from one is an open hypothesis, even though its sufficiency would be quantitative.
