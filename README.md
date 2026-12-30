# Universal Hilbert sets from rounded algebraic powers

Yuri Odagiri · Preprint · 30 December 2026

[Paper (PDF)](paper/main.pdf) · [LaTeX source](paper/main.tex) · [Project repository](https://github.com/ixixi/rounded-powers-hilbert)

## From $C_2$ to $S_5$ by rounding down

Take $q=(3/2)^m$. The five roots of

$$
x^5+qx^4+q^2x^3+q^3x^2+q^4x+q^5
$$

are $q$ times the sixth roots of unity other than $1$. The splitting field is $\mathbb{Q}(\sqrt{-3})$, with Galois group $C_2$.

Now round each coefficient down **separately**. The relative change in $q^j$ is less than $(2/3)^{jm}$. Yet for every sufficiently large $m$, the polynomial

$$
x^5+\lfloor q\rfloor x^4+\lfloor q^2\rfloor x^3+\lfloor q^3\rfloor x^2+\lfloor q^4\rfloor x+\lfloor q^5\rfloor
$$

has Galois group $S_5$ over $\mathbb{Q}$. Its splitting field has degree $120$, and no root is expressible by radicals. [Section 9.1, p. 40](paper/main.pdf#page=40) proves the eventual result. [Appendix A, p. 52](paper/main.pdf#page=52) separately verifies every index $1\le m\le 10{,}000$. The proof gives no cutoff for the last possible exception.

## How many powers can we round at once?

Fix a real algebraic number $X>1$ and distinct positive integers $D_1,\ldots,D_k$. Before rounding, all coordinates are powers of a single parameter. After rounding, can the resulting integer vectors escape **every fixed thin set**?

[Theorem I, p. 2](paper/main.pdf#page=2) gives an exact answer. Choose any sequence of integer vectors with $z_{m,i}=X^{D_i m}+O(1)$. This sequence visits every fixed thin set over every number field only finitely often **if and only if** $k<r(X)$.

If no positive integral power of $X$ is Pisot or Salem, then $r(X)=\infty$. Otherwise take the least such exponent $h$ and put $\beta=X^h$, of degree $d$ over $\mathbb{Q}$.

| First exceptional power $\beta$ | Threshold $r(X)$ |
| --- | --- |
| Pisot nonunit | $d$ |
| Pisot unit | $d-1$ |
| Salem number | $d/2$ |

For $X=3/2$, every $k$ works. This explains why the rounded quintic eventually retains the full group of a generic monic quintic. For $X=1+\sqrt{3}$, one coordinate works and two already fail, however far apart the exponents are. [Section 8.6, p. 35](paper/main.pdf#page=35) identifies the residue classes responsible for failure.

## A quintic built from the digits of $\sqrt{2}$ and $\sqrt{3}$

Read the first $m$ digits after each decimal point as an integer. Use the two integers as the linear and constant coefficients of

$$
x^5+\lfloor (\sqrt{2}-1)10^m\rfloor x+\lfloor (\sqrt{3}-1)10^m\rfloor .
$$

This quintic also has group $S_5$ over $\mathbb{Q}$ for every sufficiently large $m$. The two coefficients now grow at the same rate. The decisive fact is that $1,\sqrt{2}-1,\sqrt{3}-1$ are linearly independent over $\mathbb{Q}$. [Section 9.6, p. 44](paper/main.pdf#page=44) gives the leading-digit criterion and the argument for this family.

The paper also determines the maximum upper density of visits to a thin set for polynomial centers with algebraic coefficients and constructs a thin set attaining it. Its general tuple criterion uses geometric generic fibers and finitely many power tests. The uniform specialization theorem allows the number field and polynomial to vary under degree bounds and a common budget for height, log discriminant and log error. Section 10 studies primes of multiplicity one, the gap between two rounded powers and root field discriminants.

## Palomar comparison

[Challenge](PalomarRPH/Challenge.lean) · [Solution](PalomarRPH/Solution.lean) · [Comparator configuration](comparator.json) · [Formalization metadata](formalization.yaml)

The Challenge states the following five results using Mathlib. The Solution imports the proof library and supplies proofs without importing the Challenge. Only the five designated statements in the Challenge have proof holes. The permitted axioms are `propext`, `Quot.sound` and `Classical.choice`.

| Declaration in `PalomarRPH` | Statement compared | Proof in the library |
| --- | --- | --- |
| `threshold` | The four-way equivalence in Theorem I, with the explicit formula for the threshold above | `RPH.Final.entryI` |
| `multiplicative_rank` | At finite threshold, the conjugates of the first exceptional power generate a group of rank $r(X)$ | `RPH.Frame.rank_link`, `RPH.Coeff.first_collapse` and `RPH.Sparse.threshold_eq` |
| `geometric_quintic` | The geometric-series quintic in Section 9.1 eventually has Galois group $S_5$ | `RPH.Main.quintics`, first conclusion |
| `split_quintic` | The same conclusion for the rounded coefficients of the polynomial with roots $j(3/2)^m$, $1\le j\le 5$ | `RPH.Main.quintics`, second conclusion |
| `decimal_quintic` | The decimal quintic in Section 9.6 eventually has Galois group $S_5$ | `RPH.Digits.decimal` |

For the threshold, a thin set is defined geometrically using closed loci and dominant covers. The uniform condition quantifies over the number field and polynomial after choosing a common positive budget rate and starting index for each pair of degree bounds. The quintic statements require degree five, separability and the full permutation action on the roots. The threshold and the three quintics use the five general inputs proved in `RPHInputs.Results`.

The rank statement uses a Galois number field containing $\beta=X^h$. For some $q>0$, the group generated by all $\sigma(\beta)^q$ is isomorphic to $\mathbb{Z}^{r(X)}$. This is the image of the original group under the $q$-th power map. The kernel is finite, so the two groups have the same rank.

The comparison covers precisely these five statements. The other main theorems, further consequences for the quintics and the finite checks in Appendix A belong to the larger development. The paper and its TeX source are unchanged from the [paper release](https://github.com/ixixi/rounded-powers-hilbert/tree/800d00483b5eb44dcd5a10b0ae6efb3dd6ef716b). This branch uses Lean's module system and splits the large declaration audit into three files.

To build the two comparison modules and compare their declarations, run

```sh
lake build PalomarRPH.Challenge PalomarRPH.Solution
lake comparator --config=comparator.json
```

## Lean

This build includes proofs of all five general inputs listed below. Use Lean 4.35.0 as specified in `lean-toolchain` and the mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679` pinned in `lakefile.toml`. From the project root, run

```sh
lake build
lake env lean checks/VerifyFinal.lean
lake env lean checks/Verify1.lean
lake env lean checks/Verify2.lean
lake env lean checks/Verify3.lean
lake env lean checks/VerifyInputs.lean
lake env lean checks/VerifyBranches.lean
lake env lean checks/VerifySupplies.lean
```

Use `import RPHInputs` for the results with the general inputs supplied. To check these results directly, run `lake env lean checks/VerifyFinal.lean` after the build. It checks each witness against its required proposition, each main declaration against its full statement, and the references to the witnesses in the four proof terms. A witness such as `RPH.Final.proofP` has `RPH.Series.BranchPurity` as its conclusion. The check rejects extra arguments and any axiom outside `propext`, `Classical.choice` and `Quot.sound`.

The other verification files print the types, proof terms and axioms. They cover the original statements, the proofs of the five inputs and their applications, including the individual proof steps.

| Theorem | Declaration | Scope |
|---|---|---|
| I | `RPH.Final.entryI` | The four equivalent tests for distinct exponents. |
| II | `RPH.Final.entryII`, `RPH.Final.entryII_seed` | The local frame and the Laurent data on the individual residue classes, including their unions. |
| III | `RPH.Final.entryIII`, `RPH.Final.entryIII_shift`, `RPH.Final.entryIII_cases` | The exact polynomial center, a bounded change of center, and the frequency and window statements. |
| IV | `RPH.Final.entryIV`, `RPH.Final.entryIV_exists` | The prime estimates on the good classes with the given coefficient data or with data obtained from the algebraic coefficients. |

The parameterized statements below remain available through `import RPH`. Their applications are in the `Recheck` namespace inside `RPH`.

| Declaration | Scope |
| --- | --- |
| `RPH.Main.sparse_threshold`, `RPH.Main.sparse_frequency` | Classification and optimal visit density for arbitrary distinct positive exponents. |
| `RPH.Main.local_tuple`, `RPH.Main.local_frequency`, `RPH.Main.bounded_result` | Criteria for finite exponential sums, passing classes and bounded approximations. |
| `RPH.Sparse.mixed_rows`, `RPH.Sparse.fixed_rows` | Relative algebraic closedness for vector coefficients and the fixed-product variant. |
| `RPH.Coeff.criterion`, `RPH.Coeff.frequency`, `RPH.Coeff.progression` | Rational row spaces, visits and uniform specialization on each class. |
| `RPH.Coeff.affine_criterion`, `RPH.Coeff.quartic_frequency`, `RPH.Digits.decimal` | Affine times, a maximum density of one half and a quintic defined by two decimal expansions. |
| `RPH.Coeff.simple_primes`, `RPH.Coeff.simple_infinite` | Three estimates for moving squarefree equations on the passing classes. |
| `RPH.SimplePrime.Gap.finite_threshold`, `RPH.SimplePrime.gap_infinite` | Local corrections and estimates for the gap between the first two rounded powers. |
| `RPH.SimplePrime.Quadratic.correction_needed` | A nonunit example with a linear loss at the prime 2. |
| `RPH.Disc.fields`, `RPH.Disc.quintics` | The absolute discriminant of the field generated by any root, including the two rounded quintic families of Section 9.1. |
| `RPH.not_uniformOn_normalized`, `RPH.Primitive.specialization_on` | A diagonal sequence with fixed coefficient position, and the primitive-element argument on a prescribed set of times. |
| `RPH.Main.laurent_seed_result`, `RPH.Main.laurent_finite`, `RPH.Main.laurent_subunions` | Real Laurent models given separately on the residue classes, finite testing and unions of successful classes. |
| `RPH.GeometricField.pullback_degree`, `RPH.GeometricField.square_obstruction` | The degree bound after a common power and the obstruction at equal positive dimensions. |
| `RPH.Coeff.quartic_frequency_by_conjugate` | The negative conjugate of the quartic base excludes exponent one. |
| `RPH.SimplePrime.divisibility_int`, `RPH.Coeff.Data.simple_primes_on_good` | The divisibility chain, moving equations supplied only at good times, each admissible prime set and the contribution of repeated prime factors. |
| `RPH.Coeff.Data.simple_primes_on_good_of_boundedDiff` | The same prime estimates when the center differs from the exact coefficient sum by a bounded sequence. The points and equations need only be supplied on good classes. |
| `RPH.Ordering.models_eventually`, `RPH.Ordering.labels_preserved` | The normalized discriminant, total degree at most `dD` for the monic model, and a single labeling respecting every monic factor. |
| `RPH.Main.by_exact_bounds`, `RPH.Sharp.of_test` | Uniform specialization via the packing bound, the trace construction and orbit divisibility. The converse uses the exact height of the power test. |
| `RPH.Uniform` | Definition of the quantitative specialization property in Section 2. |
| `RPH.uniform_iff_root_exclusion` | The full uniform statement is equivalent to excluding specialized roots of monic families with no generic root, under the same quantifiers and bounds. |
| `RPH.uniform_iff_rational`, `RPH.Trace.reduction` | The same equivalence with the test restricted to the rationals, including the quantitative trace estimates. |
| `RPH.uniform_iff_irreducible` | The equivalent test for rational families of root degree at least two, irreducible over the parameter function field, with arbitrary leading coefficient. |
| `RPH.Ordering.ordering_comparison`, `RPH.resolvent_construction` | Comparison of the permutation images under good specialization and construction of the bounded resolvents. |
| `RPH.Uniform.avoid` | Given uniform specialization, bounded roundings avoid each fixed polynomial thin set eventually. |
| `RPH.Frame.exists_tuple`, `RPH.Frame.rank_link` | Construction of the field and torus data, and identification of the finite conjugate rank under the stated divisibility condition. |
| `RPH.Survivors.survivors`, `RPH.ProjectionChange.regular` | The surviving coordinates are power sums after every common power substitution. The geometric test is unchanged by the choice of quotient coordinates. |
| `RPH.Projection.frame_coordinates`, `RPH.Small.small` | Rational projection and sublinear height for the projected shifts. |
| `RPH.Constants.image_thin` | Thinness of the whole translated image when the geometric test fails, including descent to the original number field. |
| `RPH.Frame.necessary_good`, `RPH.Frame.above_failure` | Necessity of the geometric condition and failure of polynomial avoidance for any bounded rounding at or above the finite threshold. |
| `RPH.Conjugate.trace_model`, `RPH.Conjugate.small_basis` | The rational trace polynomial and existence of a basis of small height. |
| `RPH.Descent.thin_descent` | Descent of polynomial thin sets on integer inputs from any number field to the rationals. |
| `RPH.GenericApplications.generic_rows`, `RPH.Series.sample_field` | Genericity for Laurent polynomials and the parameter field for the rational root problem, assuming the fixed Subspace Theorem. |
| `RPH.Presentation.fixed_presentation`, `RPH.RegularConstants.regular_after_power` | Descent of the coefficients of the generic root and preservation of the relative closure condition in the pullback from the tuple criterion. |
| `RPH.Frame.uniform_of_covers`, `RPH.Frame.tuple_of_covers`, `RPH.Frame.full_of_covers` | Conditional sufficiency for uniform specialization, the tuple criterion and the nonintegral case. |
| `RPH.CharacterChange.translated_power`, `RPH.LatticeCases.standard` | Reduction via the full character lattice to the three standard families after all common powers. |
| `RPH.Newton.regular_iff`, `RPH.Reciprocal.regular_iff`, `RPH.ClosedFibres.remaining_iff` | Conversion to elementary symmetric functions and reduction of the three tests to relative algebraic closedness. |
| `RPH.SumFibres.free`, `RPH.SumFibres.product`, `RPH.SumFibres.pair` | Integrality over the geometric generic point for all three maps over arbitrary fields of characteristic zero, below the rank. |
| `RPH.Frame.exists_at`, `RPH.Frame.power_good`, `RPH.Main.power_tuple` | Any positive multiple of the torsion exponent can serve as period. Arbitrary distinct positive exponents at infinite threshold give the geometric condition. The same geometric inputs as below yield uniformity. |
| `RPH.BoundaryFull.threshold` | For the same translate, algebraic independence, finite extensions of equal degree over the fixed splitting field and over the complex numbers, divisibility by the rank power of two, and infinitely many visits to one thin set. |
| `RPH.BoundaryPoints.threshold`, `RPH.BoundaryPoints.failure` | Thinness of the full image on torus points over the splitting field, of its cylinder, and of the restriction to rational points. The same subsequence witnesses failure. |
| `RPH.PointAffine.thin_pull`, `RPH.PointAffine.uh_rounded` | Pullback on all field-valued points of a surjective affine projection and the application to roundings. |
| `RPH.ParameterRational.sample_field`, `RPH.ParameterRational.irreducible_roots` | Minimal rational closure and scalar extension for the same subsequence, followed by the rational root exclusion. |
| `RPH.Moving.Total.matrix_liminf`, `RPH.IntegralSharp.arch_bound`, `RPH.BoxHalf.kernel_error` | Moving bases of bounded total degree, the archimedean factor two before taking the local exponent and the half-width box estimate. |
| `RPH.GapBinet.fibonacci_below`, `RPH.GapBinet.trace_cover` | Two proofs of nonsquareness using simple roots and a linear factor, respectively. |
| `RPH.Boundary.threshold` | At and above the finite threshold, one translate on an infinite subsequence of the even progression, the degree obstruction and a thin set over the rationals. |
| `RPH.FreeClosure.regular`, `RPH.FreeClosure.regular_product`, `RPH.FreeClosure.regular_pair`, `RPH.FreeClosure.tests` | Algebraic independence and relative algebraic closedness for all three families in Section 8 after every common power. |
| `RPH.Pointwise.comparison`, `RPH.Pointwise.Extension.descent` | Polynomial tests on all field-valued points of affine space and descent through every finite separable field extension. |
| `RPH.Pointwise.chart_thin`, `RPH.Pointwise.necessity` | Necessity by factoring the entire translated Laurent chart through the finite normalization. |
| `RPH.Primitive.specialization` | Realization of a finite Galois extension by a primitive element and preservation of its regular action under uniform specialization. |
| `RPH.BasisVolume.small_conjugates`, `RPH.BasisVolume.reduction` | An integral rational basis with explicit conjugate bounds by averaging cubes and packing balls, and its application to varying fields. |
| `RPH.Covers.geometric_iff`, `RPH.Covers.exponential` | Comparison with thinness for integral schemes on integer inputs and exponential avoidance given uniform specialization. |
| `RPH.PrimePower.all_powers`, `RPH.IntegralObservation.costs` | Simultaneous choice of the pole, an integral basis and denominators, and evaluation bounds in a finite extension. |
| `RPH.Box.Data.Chart.imageBasis`, `RPH.Series.lift` | Bases for the same image at all places and the reduction of finite étaleness to the branch estimate and purity using the Subspace Theorem. |
| `RPH.GeometricField.affine_iff`, `RPH.GeometricField.finite_criterion` | Geometric integrality and relative algebraic closedness in characteristic zero. A finite criterion for all residue classes, via the norm to a rational function field. The second proof uses prime divisors on normalized charts and the principal-divisor test in `RPH.Kummer.principal_tests`. |
| `RPH.RegularConstants.psi_iff`, `RPH.RegularConstants.psi_all` | Recovery of the condition from one translated chart and its persistence under arbitrary extensions of constants and addition of independent coordinates. |
| `RPH.FiniteMatrix.same_columns`, `RPH.FiniteMatrix.matrices_108` | Equality of column spaces before and after deletion, ranks and weights for all 108 matrices over the field with 101 elements. |
| `RPH.Specialization.fixed`, `RPH.Specialization.generic_rows`, `RPH.Specialization.dominates` | Application of the fixed-form Subspace Theorem, genericity, and dominance under the geometric condition. |
| `RPH.Main.independent` | Independence of the geometric criterion from all frame choices, under the same five general inputs. |
| `RPH.Joint.generic_direct`, `RPH.Joint.simultaneous`, `RPH.Joint.Direct.linearDisjoint` | The direct product for the generic family, simultaneous specialization under uniformity and linear disjointness from the other factors' compositum. |
| `RPH.Main.from_threshold` | Symmetric groups and distinct real roots simultaneously for the individually rounded split polynomials, under the geometric inputs below. |
| `RPH.Main.gap_threshold`, `RPH.Main.matrix`, `RPH.Main.rational` | Applications to the gap, rounded combinations and rational functions with arbitrary values at the initial poles, under the same geometric inputs. |
| `RPH.FiniteProduct.checks` | Orders of all 54 groups in the finite permutation model. |
| `RPH.Main.real_threshold`, `RPH.Main.types` | The threshold in terms of the complex roots of a real number’s minimal polynomial. The criterion uses the five general inputs below. |
| `RPH.Applications.golden_not_uh`, `RPH.Applications.sqrt_three_not_uh` | The two trace obstructions in Section 9.3. |
| `RPH.Groups.split_five_real` | Five distinct real roots eventually for the split family with base greater than one. |
| `RPH.Groups.quintics`, `RPH.Applications.no_perfect_powers` | Given the respective instances of `Uniform`, the individual symmetric groups and the exclusion of all exponents at sufficiently late times. |
| `RPH.FinitePrimeFactors.least`, `RPH.FinitePrimeTable.maximum` | Least primes of both factorization types throughout the table and the maximum witness at index 3841. |
| `RPH.FinitePrimeGroup.all_rows` | For each index from 1 through 10,000 the geometric-series quintic is irreducible with the full symmetric group. The degree is 120 and no complex root is expressible by radicals, by `RPH.ChartCriteria.quintic_table`. |
| `RPH.FiniteSquares.full_rows` | The four rows in the square table, including both floors and the nonnegative square root, are the only ones in that interval. |

The equivalence of polynomial tests and geometric thinness on all rational points uses finite affine open covers and the function field of an integral scheme. The proof of the converse uses the primitive part of the equation and its content.

The fixed-form Subspace Theorem is included under [vendor/subspace](vendor/subspace/README.md). The bundled modules come from [Subspace-Theorems](https://github.com/rwst/Subspace-Theorems/tree/e345643c2531c6902c38d316c3490f5b55b182cc). The four compatibility changes for Lean 4.35.0 are documented with the [license](vendor/subspace/LICENSE).

The entry points `RPH.Main.finite_tuple` and `RPH.Main.real_threshold` depend on five general inputs.

- `RPH.LogForm.RegularFactorial` states that regular local rings are factorial. The proof is in the bundled algebraic geometry library under [vendor/vojta](vendor/vojta/README.md). The application to simultaneous effective divisors for all translated coordinates is `RPH.LogForm.all_effective`.
- `RPH.Series.BranchPurity` is the local purity theorem. It follows from the [local purity library](vendor/pcf/README.md). The checks for the Laurent normalization give `RPH.Series.purity_of_branch`.
- `RPH.Splitting.Comparison` describes the comparison of complex finite étale covers with finite permutation actions. We use [complex points of finite étale maps and reflection of isomorphisms](vendor/stableadams/README.md), [fibers under base change](vendor/relative/README.md) and [monodromy of topological covers](vendor/tauceti/README.md). The power map on the fundamental group and descent of all projections give `RPH.Splitting.etale_splits`.
- `Setup` and `RPH.VojtaUse.Truncated` give the geometric and arithmetic setup and the truncated height inequality. This build includes the [definitions and proofs](vendor/vojta/README.md) with their [license](vendor/vojta/LICENSE). It verifies the degree-one application and the vanishing of the truncated count for the original boundary. For the enlarged boundary the count is bounded by the logarithm of the radical.

The prime estimates in `RPH.Coeff.simple_primes` and the gap asymptotics require only `Setup`, `RPH.VojtaUse.Truncated` and `RPH.LogForm.RegularFactorial`. Two applications on the same model compare the original boundary with its enlargement. The discriminant results also use uniform specialization, which brings in the other two inputs. The appendix distinguishes the separate verification of the truncated inequality from this build.

The parameter sequence on a single smooth model has sublinear height for every fixed projective embedding by `RPH.ModelHeight.parameter_points`. Its agreement with the projected points is `RPH.ModelHeight.OverBase.projected_points`. The common smooth parameter model and its map from the resolved cover are used in `RPH.ModelHeight.pole_bound_over_base`. The proof constructs the simultaneous normalization map, the pullback of the product of coordinate bundles, independent sections of bounded total degree, the interior Jacobian comparison and the pullbacks of both pole corrections. It yields `RPH.Main.uniform_over_base` and `RPH.Main.tuple_over_base`. The logarithmic canonical bundle and the first auxiliary line have explicit rational frames. The local equations, the comparison of norms and the pole bound are `RPH.ModelHeight.Cover.logarithmic_model` and `RPH.ModelHeight.pole_bound_of_divisors`. For arbitrary finite extensions, `RPH.Main.etale_of_points` starts with lifted points on an affine chart. The separate argument in Section 7, including the product over embeddings, the volume estimate and local factor bounds, is `RPH.Main.by_conjugatesAt` for general centers. The power-tuple version is `RPH.Main.by_conjugates`.

For the product of the coordinate bundles, `RPH.ModelHeight.OverBase.height_identity` computes the height from the generating pairs. `RPH.ModelHeight.OverBase.height_comparison` compares it with the three projective heights on the lifted sequence. `RPH.ModelHeight.Cover.outside_poles` uses the local height of the pole divisor at the same centers of reduction for both inequalities. `RPH.ModelHeight.pole_bound_three_heights` combines the two steps. Its applications are `RPH.Main.uniform_by_heights`, `RPH.Main.tuple_by_heights`, `RPH.Main.by_heights` and `RPH.Main.joint_by_heights`. The last two also use the full torus image in the necessity argument.

The proofs include the direct algebraic arguments over any field of characteristic zero for the three families of consecutive power sums in Section 8 and the diagonal argument for the generic direct product in Section 9. The alternative arguments using complex monodromy include critical-value separation, complex coverings of punctured lines, generators for their fundamental groups and the finite permutation calculations. For the three ordered covers, `RPH.Ordered.Family.free_loop`, `product_loop` and `pair_loop` lift the same based loop on every sheet. Along each path the fixed coefficients leave an algebraic Laurent expression only finitely many possible values. This gives the relative algebraic closedness tests in `RPH.Ordered.tests`. For simultaneous shifts, `RPH.GroupComparison.monodromy` compares the complex and algebraic actions. The data over a finitely generated field in `RPH.Ordered.SmallField.systems` and `RPH.Ordered.SmallField.compare_covers` preserve the chosen product and the equations of the open sets. For the three localized geometric generic fibers, `RPH.Ordered.Geometric.tests` uses transitivity to rule out nontrivial idempotents on the ordered covers. This gives `RPH.Main.by_connectedness` and `RPH.Main.joint_by_connectedness`. The algebraic arguments also give a polynomial expression for the same integral multiple in `RPH.FreeClosure.product_ring` and `RPH.FreeClosure.pair_ring`. The root substitution gives a finite field extension in `RPH.Joint.finite_model`. The proofs by direct comparison of embeddings reach the threshold and the simultaneous direct product in `RPH.Main.by_monodromy` and `RPH.Main.joint_by_monodromy` with the same five inputs.

## Rebuilding the paper

Use a TeX distribution with pdfLaTeX, latexmk, Latin Modern, AMS packages, TikZ, mathtools, microtype, booktabs, enumitem and hyperref. The reference build used TeX Live 2026.

```sh
cd paper
SOURCE_DATE_EPOCH=1798588800 FORCE_SOURCE_DATE=1 latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex
```

## Finite computations

For distributions including the files under `checks/finite`, run the following commands from the project root. They use Python 3 with SymPy, a C++17 compiler and GMP with its C++ bindings.

```sh
cd checks/finite
python3 -B quintic.py
python3 -B finite_models.py
out=$(mktemp -d)
g++ -O2 -std=c++17 independent.cpp -lgmpxx -lgmp -o "$out/independent"
"$out/independent" > "$out/independent.csv"
cmp "$out/independent.csv" certificates.csv
```

The modular certificates concern only the geometric-series quintic at base 3/2 for indices 1 through 10,000. The finite models check 54 permutation groups and 108 Laurent matrices.

## Version and licenses

[Zenodo version DOI](https://doi.org/10.5281/zenodo.25785667) · [Hexagon 2612.12131v1](https://hexagonmath.org/2612.12131v1)

The original code and comparison files are licensed under [Apache 2.0](LICENSE). The paper and its LaTeX source are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). See the [third-party notices](THIRD_PARTY_NOTICES.md) for bundled dependencies and their respective licenses.

## AI assistance

AI tools assisted with proof development and checking, preparation of the English manuscript, Lean formalization and the finite computations.
