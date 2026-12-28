# Reproduction and scope

See the [mathematical review](review.md) and [literature comparison](literature.md) for the independent reconstruction and scope of comparisons with previous work.

## Rebuild the article from either archive

Extract the ZIP into a fresh directory. In that directory run the following commands with pdfLaTeX, BibTeX, AMS classes and fonts, mathtools, microtype and hyperref installed.

```sh
pdflatex -no-shell-escape -halt-on-error main.tex
bibtex main
pdflatex -no-shell-escape -halt-on-error main.tex
pdflatex -no-shell-escape -halt-on-error main.tex
pdflatex -no-shell-escape -halt-on-error main.tex
```

The PDF is self-contained and the bibliography is generated from `references.bib`. The sources require no network access for typesetting. The arXiv ZIP contains the print sources, `anc/LICENSE.txt` and `anc/LICENSES/CC-BY-4.0.txt`.

## Rebuild the proofs from the Hexagon ZIP

Extract the archive into an empty directory. From the extracted root, run
the following commands with elan and Git installed. The first build fetches
the pinned dependencies and needs network access.

```sh
cd anc/lean
lake exe cache get
lake build Paper
```

The archive supplies the Lean sources, Lake configuration, dependency manifest
and toolchain pin. Mathlib and compiled outputs are fetched or built locally.
In a repository checkout, `make verify` also audits the declarations in
`publication.toml`. Hexagon hosts the source files without checking the proofs.

## Reproduce the computations

Run `make check` with Python 3.12 and assertions enabled, or run the scripts in [paper/anc](../paper/anc) directly. They use the standard library, fixed inputs and no external data. From an extracted Hexagon source archive run the following shell loop to repeat the finite checks.

```sh
for program in anc/*.py
do
    python3 "$program" || exit 1
done
```

- **first_hit.py** brackets the positive root between 0.296460 and 0.296461 by rational series bounds. The exhaustive three-bit run covers 6,859 ordered triples, 130,321 nonempty free sets with assignments, 72,096 histories and 16,416 multigroup cases. The six-bit sample gives 120, 79,800, 26,680 and 14,150 respectively. Expect 27,216 order restrictions, 600 divisor inequalities, 4,092 factored components and 25,200 intervals. The test mask is rational. The smooth norm estimate requires proof.
- **identities.py** checks 15,552 tree labellings, 3,744 residue and cutoff pairs, both cycle identities and 1,906 system and length pairs for the two signs.
- **check_sieve_harmonics.py** checks 823 window and degree pairs in nine hard-coded families with floating-point tolerances. This checks the sine-weighted method of the migration draft. The four displayed ratios round to 0.877885, 1.486128, 1.779006 and 1.971465.
- **profile.py** checks 424,224 windows from six systems for the new profile proof. It compares explicit survival counts to the first harmonic and the finite weighted Fourier tail. It also tests Parseval, the exceptional-divisor constraint and the monotonicity of both signed maxima under doubling. The largest residual and tail bound are diagnostic floating-point values. The asymptotic bound is proved in the paper.
- **products.py** tests the pointwise lower and upper polynomials on 6,144 corners over two laws, three lists and two orders, including the exact degree bounds and the top-degree perturbation identity. All transforms use integers. It also checks 16 parity examples. The ordered-list check covers 3,840 corners, including repetitions, gaps and both product laws. On 3,561 of these the cross term changes the central polynomial. The sharp outside cutoff uses degree three, so the two bounding polynomials have degree at most six on seven bits. The small cutoff tests the construction, independently of the large-parameter estimates.
- **coprime.py** retains an independent check of the polynomial-factor estimate in the earlier proof at `a0806b3`. It selects paired roots for 30 test polynomials and unpaired roots for 12 signed perturbations. It checks the Newton coefficients, sandwich inequalities at integers through \(6d+1\), positive Poisson gap, moment identities and nonnegative perturbed masses. Floating point is used for node selection and the displayed sample rates. The algebra after node selection uses rational arithmetic, including a rational approximation to \(1/\sqrt5\) for the perturbations. The limiting rate is established by the analytical argument in the article.
- **charlier.py** checks the polynomial gap by exact differences and Poisson factorial moments for all 78 choices of even degree $2\le d\le24$ and integer mean $1\le r\le d/2$. It verifies both signs on 18 finite binomial laws for $1\le k\le9$, using a rational version of the Laurent multiplier. The displayed maximum gap and minimum deviation, normalized by the proposed scales, are diagnostics.
- **records.py** checks the tensor expansion for 10,080 combinations of records and boundaries with 10,024 stopped branches. It checks 2,336,040 small-atom inequalities on all translates of five windows, plus 3,240 marginal probabilities on signed perturbations of binary product laws. The 1,320 relative-error checks cover all decreasing events on a fork times a chain times a binary coordinate, with four laws. These include a signed perturbation invisible within the first band budget and another perturbation giving a nonzero input error. They also test the extraction of two decreasing sets from a layer. All the identities use integer or rational arithmetic.
- **families.py** checks 1,920 evaluations of averaged trace interpolants with rational complex phases. For five weighted groups, under two product measures, it checks the support, low frequencies and pointwise envelope at 256 corners. The exponential clock law is integrated by summing over its 120 possible orderings. There are 21,870 group and face combinations. The sampled checks use rational probabilities and the rational upper bound 0.7 on the natural logarithm of two.
- **amplify.py** checks 54,630 evaluations of translated intersections on compatible and incompatible residue classes. It verifies 1,080 exact averages and 5,400 geometric probabilities including the tail, the fixed point relation, and an upper bound on the probability of a threshold error.

## Lean

Use elan with the committed toolchain and Lake manifest. Mathlib v4.36.0 resolves to `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Run `make cache` on a fresh checkout, then `make verify`. For Lean alone run `(cd lean && lake build)`. Compare [publication.toml](../publication.toml) with the types and dependencies in `build/lean-audit.txt` and the inventory in `build/coverage.json`.

The new [Range.lean](../lean/Paper/Range.lean) proves the original integer-window statement `ProgressionSieve.intervalRange` with just a scale sequence and a Boolean flag for prime-only lists. It uses the same definition of a gap as the migration. [Tests.lean](../lean/Paper/Tests.lean) retains the earlier elementary definitions and examples.

### What happened to the conditional proof?

The migration commit `b620764` records the old proof. The only use of its mathematical framework in the new proof is through elementary definitions and independently proved identities. Two old inputs deserve particular attention when comparing the versions.

1. `ProjectionInput` supplied uniform data at every allowed cutoff for both sides of the comparison. In particular, `Encoded` required restriction estimates and a limit. `Blocks` required the covariance expansion and an orthogonal extraction. The data also contained estimates connecting the abstract masses to actual errors and interval means.
2. `WaveInput` supplied prime systems and waves at the necessary scales. Their centered values, correlation and local lower bounds were part of the data.

Those inputs were theorem arguments, invisible to the list of foundational axioms. The current proof bypasses both interfaces. The old conditional implication remains in Git history. To inspect it, use `git show b620764:lean/Paper/Range.lean`.

## Centered comparison

[Comparison.lean](../lean/Paper/Comparison.lean) proves the deterministic step for arbitrary nonempty finite samples. Its witness predicate says that each miss forces \(W=0\), and that on a hit some vector in the unit ball has inner product \(1-P\) with \(Z\). It proves the charge, the identity centered at any scalar and the estimate with constants \(3Dp(1-p)+(2+8D)e\). Here \(e\) is the reference mean of \((W-P)^2+\|Z\|^2\). The three sample estimates in the type of `squareComparison` are precisely the linear, centered square and envelope inequalities. They are explicit hypotheses of this abstract lemma. Arithmetic construction of the witnesses and spacing estimates are separate claims.

See [the mathematical review](review.md) for the first reconstruction of the arguments.

## Weighted restrictions

[Cube.lean](../lean/Paper/Cube.lean) represents a bit string by the set of positions where it is one. `face` sums over all symmetric differences with subsets of the free set. Multiplying a label by global parity before summation introduces a common sign relative to the alternating sum in the paper. The squared norms agree.

[Restriction.lean](../lean/Paper/Restriction.lean) formalizes the pointwise recursive charge. [Weights.lean](../lean/Paper/Weights.lean) proves the product estimates including the square on the mask count. [Decision.lean](../lean/Paper/Decision.lean) constructs the least accepting index from arbitrary predicates that depend only on the indicated bit sets. The conclusion of `HypercubeSieve.Cube.weighted` is the full face-sum inequality, with \(L=\exp(\beta)\) and \(1+\texttt{overhead}(L)=K_\beta\). There is no input describing a switching lemma, Walsh tail or encoding. The label of the default index is required to be zero.

The additive-shift check in `identities.py` uses 663,552 choices of system, shift vector, starting point, corner and face. Both embeddings use the same four bit positions at period 12, repeating the level at 3 with independent randomness for the second bit. The exact squared face sums and the averaged Walsh coefficients are checked against the same order masses.

## Fourier order

[Cyclic.lean](../lean/Paper/Cyclic.lean) proves Fourier inversion and Parseval for vector-valued functions on a finite cyclic group with the normalization in the article. [Shifts.lean](../lean/Paper/Shifts.lean) averages the squared mixed differences for arbitrary subgroups. Moving the base corner to one with all free bits zero removes the need to keep track of conjugates in the multiplier.

[Transfer.lean](../lean/Paper/Transfer.lean) defines a system as an ordered list of periodic predicates. The hypothesis `periodic` expresses exactly invariance under adding multiples of the specified modulus. [Levels.lean](../lean/Paper/Levels.lean) identifies the active bits at each frequency by additive order. [Moment.lean](../lean/Paper/Moment.lean) proves the full first-hit estimate and the squared Fourier tail. The frequency weight is a real power of `addOrderOf`, with no restriction on the prime factors. `Good β` requires the strict inequality for the continuation cost. No asymptotic or number-theoretic estimates are inputs. The separate random digit tree proof is in prose.

## The cutoff

[Differences.lean](../lean/Paper/Differences.lean) and [Smooth.lean](../lean/Paper/Smooth.lean) construct the kernel by iterated interval integrals. [Chains.lean](../lean/Paper/Chains.lean) telescopes on finite products of chains. A choice of at most one level per prime corresponds to a divisor, with its highest selected level specifying the exponent. [Mass.lean](../lean/Paper/Mass.lean) bounds the sum of factorial weights by selecting the first entry of an ordered tuple. [Factorization.lean](../lean/Paper/Factorization.lean) combines the results for a downward closed collection of levels.

[PrimeCutoff.lean](../lean/Paper/PrimeCutoff.lean) proves the identity for every character of the given common period and every test modulus. In [Resolution.lean](../lean/Paper/Resolution.lean) the record `Resolution` includes row and column norm bounds, vanishing above the specified order, the low-order identity and the factorization through the order after restriction. `Resolution.smooth_exists` constructs this record under explicit size, rank and scale hypotheses. The real entries are embedded in a complex Euclidean space. Only orders present in the finite group are needed.

## Finite interval bound

[Multiplier.lean](../lean/Paper/Multiplier.lean) groups frequencies after restriction to a class. [Slices.lean](../lean/Paper/Slices.lean) and [Polynomials.lean](../lean/Paper/Polynomials.lean) construct the smoothed sum, low projection and vector polynomial and derive the two witness properties. [Envelope.lean](../lean/Paper/Envelope.lean) controls the reference mean of the error polynomial by the squared tail bounds.

[Arcs.lean](../lean/Paper/Arcs.lean), [Geometric.lean](../lean/Paper/Geometric.lean) and [Gram.lean](../lean/Paper/Gram.lean) use a finite telescoping sum for separated points, the exact geometric sum identity and the symmetric row estimate. [Windows.lean](../lean/Paper/Windows.lean) removes the endpoint averaging. [Linear.lean](../lean/Paper/Linear.lean) gives the extra saving in the row at zero. [Density.lean](../lean/Paper/Density.lean) gives the lower bound for the probability of a nonempty union.

[Finite.lean](../lean/Paper/Finite.lean) combines these results. The theorem `System.smooth_compare` assumes no witness, spacing, projection, moment or wave input. The common period is any positive integer. The start is a residue modulo that period and the average runs over the first X natural numbers translated by that residue. This includes every integer interval and allows repeats. In the explicit bound, `loss T X` means three times the ceiling of T squared, divided by X.

## Exponential and fixed-power theorems

Start with [Sieve.lean](../lean/Paper/Sieve.lean). The four statements use ordinary finite sets of forbidden residues, integer translates of the first X nonnegative integers and a positive period M divisible by every test modulus. The test count m and common period M are independent. Empty bad sets need no rank bound. [Integers.lean](../lean/Paper/Integers.lean) proves that the integer count equals the cyclic one, using reduction modulo each test period even for negative starts.

[Rate.lean](../lean/Paper/Rate.lean) brackets the unique positive threshold using Taylor bounds with rational endpoints. [Period.lean](../lean/Paper/Period.lean) estimates incomplete periods relative to the union probability. [Scale.lean](../lean/Paper/Scale.lean) and [Exponential.lean](../lean/Paper/Exponential.lean) choose a common constant depending only on the requested exponent. [General.lean](../lean/Paper/General.lean) removes the rank parameter using the harmonic sum and the elementary bound on the number of prime factors. [Powers.lean](../lean/Paper/Powers.lean) proves the fixed-power corollary including bounded Y. None of these proofs uses either input of the earlier conditional argument.

[Sharp.lean](../lean/Paper/Sharp.lean) instead takes a coordinate for each distinct modulus. The resolution uses an indicator of the order after restriction. The conclusion of `System.sharp_compare` holds for every Q at least one, including lists with repetitions.

## The prime construction

[Box.lean](../lean/Paper/Box.lean) proves bijectivity of the CRT coordinates. [ProductWave.lean](../lean/Paper/ProductWave.lean) gives an equality of complex numbers at every frequency, with the sign convention chosen to give a positive phase on the right. [First.lean](../lean/Paper/First.lean) connects the elementary sine inequalities to actual geometric sums. [Oscillation.lean](../lean/Paper/Oscillation.lean) transfers Fourier coefficients to translated interval averages and bounds each nonzero-frequency magnitude by both signed extremes.

[Residues.lean](../lean/Paper/Residues.lean) constructs lists with one test per integer modulus up to m, using the empty forbidden set for each unused modulus. The comparison uses the period m factorial and arbitrary integer starts. [Delta.lean](../lean/Paper/Delta.lean) takes the supremum over these grouped systems and all starts. Inserting zero has no effect for any of the families considered. [Primes.lean](../lean/Paper/Primes.lean), [Length.lean](../lean/Paper/Length.lean) and [Lower.lean](../lean/Paper/Lower.lean) choose the primes and prove the exponential lower estimates. The proof uses Mathlib’s bounds on Chebyshev functions and requires no prime distribution hypothesis.

## Range theorem

[DeltaUpper.lean](../lean/Paper/DeltaUpper.lean) takes suprema of the uniform upper bounds, including the initial range at fixed rank. [Boundary.lean](../lean/Paper/Boundary.lean) treats any sequence of lengths tending to infinity with moduli bounds between two and the interval length. It proves the lower obstruction at every index sufficiently far out where the square-root boundary is reached, with coefficient log π. This allows oscillating sequences.

[AllPowers.lean](../lean/Paper/AllPowers.lean) proves the equivalences using Mathlib’s large-O and little-o relations. The divergence statements mean convergence to positive infinity. [Subpower.lean](../lean/Paper/Subpower.lean) proves an explicit obstruction with $\lfloor1/\delta\rfloor+1$ factors and deduces the two positive lower limits and the exact vanishing criterion at bounded rank. The statement `necessary_all` is one direction of the unrestricted question.

## Improved exponents at fixed rank

[Balanced.lean](../lean/Paper/Balanced.lean) proves the extremal inequality at equal logarithmic costs using a tangent inequality. [Grouped.lean](../lean/Paper/Grouped.lean) and [FaceWeight.lean](../lean/Paper/FaceWeight.lean) charge only those faces with at most one level per prime. The generalized submultiplicative version of the charge estimate covers both this choice and the original product weights. [RankMoment.lean](../lean/Paper/RankMoment.lean) recovers the full order weight by telescoping along each chain.

The predicate 'allows' is a disjunction of the two explicit numerical conditions, with a rank bound in the second case. Both lead to a proved Fourier estimate. [RankRate.lean](../lean/Paper/RankRate.lean) proves existence, uniqueness, strict improvement over the original root, the rank-one value and the rank-two numerical inequality. The statement 'sieve_rank' in [Sieve.lean](../lean/Paper/Sieve.lean) uses the same interval and arbitrary common period as 'sieve'. The example of failure at the endpoint for vector labels remains a written proof.

## Product laws and bounded independence

[Law.lean](../lean/Paper/Law.lean) and [Resample.lean](../lean/Paper/Resample.lean) define arbitrary finite laws and the independent measure on a product of possibly different alphabets. All assertions about the constructed polynomials are pointwise, even at letters of mass zero. [Components.lean](../lean/Paper/Components.lean), [Orthogonal.lean](../lean/Paper/Orthogonal.lean), [ProductFaces.lean](../lean/Paper/ProductFaces.lean) and [ProductMoment.lean](../lean/Paper/ProductMoment.lean) use a two-sample involution to prove the component moment. [Bits.lean](../lean/Paper/Bits.lean), [BitCost.lean](../lean/Paper/BitCost.lean) and [BitMoment.lean](../lean/Paper/BitMoment.lean) prove the stronger fair-bit statement by bounding the two generating functions together.

[Degree.lean](../lean/Paper/Degree.lean) defines degree at most k as a sum of terms each depending on at most k coordinates. The matching hypothesis is equality of expectations for every function of every set of at most k coordinates. [Outside.lean](../lean/Paper/Outside.lean) proves preservation on a fiber over a witnessing assignment. [ProductMask.lean](../lean/Paper/ProductMask.lean) specializes the factorization. [Sandwich.lean](../lean/Paper/Sandwich.lean) and [ProductGap.lean](../lean/Paper/ProductGap.lean) construct the two pointwise bounds and prove their gap estimate. [Independence.lean](../lean/Paper/Independence.lean) derives the uniform constants.

[Multilinear.lean](../lean/Paper/Multilinear.lean) translates degree into explicit squarefree monomials on the fair cube and proves that matching the uniform law is exactly the usual probability condition on patterns. [DNF.lean](../lean/Paper/DNF.lean) permits any predicates of the specified width in the main result. The size bound is stated for formulas reduced to terms with a prescribed pattern on a finite set of positions. It gives the free truncation bound with error \(m2^{-w}+C\exp(-\gamma k/w)\). [Accuracy.lean](../lean/Paper/Accuracy.lean) proves sufficient orders of independence for the stated accuracy. The size version uses \(2m\le\varepsilon 2^w\), which is weaker than the choice in the paper. [Parity.lean](../lean/Paper/Parity.lean) and [Blocks.lean](../lean/Paper/Blocks.lean) construct the example on \(mw\) bits and prove all its proper marginals are uniform.

## The golden-ratio estimate

[NoSuccess.lean](../lean/Paper/NoSuccess.lean) states the probability theorem for subsets of an arbitrary finite probability space. The only matching condition is the formula for intersections, for all subfamilies of size at most $k$. This covers any joint law of a finite list of Bernoulli variables. The explicit constant is $64e^{13}$. It has been chosen for ease of proof.

[Newton.lean](../lean/Paper/Newton.lean) and [Poisson.lean](../lean/Paper/Poisson.lean) handle real polynomials, coefficient extraction and sums of the Poisson series. [Charlier.lean](../lean/Paper/Charlier.lean) proves orthogonality from a recurrence and summation by parts. [Christoffel.lean](../lean/Paper/Christoffel.lean) and [SiftPoly.lean](../lean/Paper/SiftPoly.lean) build the normalized kernel, initial zeros, both bounds and the identity for the mean gap.

[PoissonIntegral.lean](../lean/Paper/PoissonIntegral.lean) proves the integral formula by recursion using Mathlib's gamma integral and the factorial upper bound from Stirling's decreasing sequence. [Saddle.lean](../lean/Paper/Saddle.lean) works on a right interval of length $\sqrt r$. [Stack.lean](../lean/Paper/Stack.lean) through [KernelBound.lean](../lean/Paper/KernelBound.lean) sum enough nearby degrees to give an absolute constant. [Golden.lean](../lean/Paper/Golden.lean) proves a family of bounds for arbitrary real $u\ge1$ by the tangent inequality for $e^t-e^{-t}$. Taking $u=\varphi$ removes the dependence on $r$ from the exponential term. [CharlierSize.lean](../lean/Paper/CharlierSize.lean) and [ZeroBounds.lean](../lean/Paper/ZeroBounds.lean) extend to nonintegral means with explicit bounds for Newton coefficients.

[CountLaw.lean](../lean/Paper/CountLaw.lean) and [CountTransfer.lean](../lean/Paper/CountTransfer.lean) realize the auxiliary counts by nonnegative masses on the natural numbers and their convolutions. Matching moments at every order on each auxiliary distribution is proved using binomial addition and absolutely convergent series. [CountError.lean](../lean/Paper/CountError.lean) accounts for errors on intersections. [Trials.lean](../lean/Paper/Trials.lean), [Thin.lean](../lean/Paper/Thin.lean) and [Bernoulli.lean](../lean/Paper/Bernoulli.lean) prove the finite bound with an explicit cost for approximate intersection probabilities and deduce the estimate for exact matching. Marginals zero and one are handled separately. The matching lower laws by Laurent coefficients and the asymptotic transition statement remain in prose.

## Intervals with coprime coordinates

[BlockCRT.lean](../lean/Paper/BlockCRT.lean) and [BlockError.lean](../lean/Paper/BlockError.lean) prove the complete-period formula and the relative error on every intersection. [BlockLists.lean](../lean/Paper/BlockLists.lean) implements grouping by divisibility. The maximal moduli among the nonempty tests are pairwise coprime when each has at most one prime factor. Both that case and the case of pairwise coprime moduli appear directly in the final statements [sieve_coprime](../lean/Paper/Coprime.lean) and [sieve_rare](../lean/Paper/RareSieve.lean).

The finite estimates use $D=\log X/(\log Y+6)$ in [BlockScale.lean](../lean/Paper/BlockScale.lean). [Rare.lean](../lean/Paper/Rare.lean) and [Relative.lean](../lean/Paper/Relative.lean) use the tilt $u=1+t$ to obtain a cubic exponent without inverse hyperbolic functions. [RareBlocks.lean](../lean/Paper/RareBlocks.lean) proves the relative estimate for $2\lambda+5\le D(1-t^2)$, for $0\le t\le1$. [RareInterval.lean](../lean/Paper/RareInterval.lean) treats the short periods and initial range separately. Lean proves these finite inequalities. The limiting consequence of the sufficient condition in the article is a deduction in prose.

## Reduction to one fixed power

[Witnesses.lean](../lean/Paper/Witnesses.lean) uses the local certificate that every hit lies on an entire class of some modulus at most $Y$. The certificate for an intersection uses the least common multiple. [WitnessSystem.lean](../lean/Paper/WitnessSystem.lean) converts the result back to the grouped integer residue sets used to define $\Delta$. It proves equality of the missed indicator on all integers and equality of the averages even when the ambient period differs from the factorial period.

[Mixtures.lean](../lean/Paper/Mixtures.lean) proves the geometric formula directly from finite randomizations. A mixture satisfies every closed linear inequality valid for the original indicators. Independent multiplication, union, translation averages, scaling by a probability and pointwise limits preserve the relevant inequalities. Thus [Gate.lean](../lean/Paper/Gate.lean) can apply the same discrepancy bound to the limiting formula for the expected probability. No infinite congruence system is added to the supremum.

[WindowDecay.lean](../lean/Paper/WindowDecay.lean) gives a bound for the variance of all starting points by the first-hit moment. [Normalize.lean](../lean/Paper/Normalize.lean) obtains a single system with a large absolute gap from the comparison of the extremal windows. [GateComparison.lean](../lean/Paper/GateComparison.lean) chooses the orientation once, before taking both means. [Amplification.lean](../lean/Paper/Amplification.lean) proves the finite estimate for $\rho\ge10^6$ and $m\le\rho$. The proof in the paper allows bounded $\rho$ by increasing the absolute constant.

[FixedGap.lean](../lean/Paper/FixedGap.lean) and [Reciprocal.lean](../lean/Paper/Reciprocal.lean) prove the uniform bound from a fixed-power gap. [SinglePower.lean](../lean/Paper/SinglePower.lean) proves all three equivalences including the diagonal subsequence argument. In the namespace `HypercubeSieve.Amplify`, inspect `#print Subpower`, `#print SinglePower`, `#print Reciprocal` and `#check equivalent`. The last theorem proves the equivalence without assuming any of the three statements.
