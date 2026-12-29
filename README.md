# Universal Hilbert sets from rounded algebraic powers

Yuri Odagiri · Preprint · 30 December 2026

[Paper (PDF)](paper/main.pdf) · [LaTeX source](paper/main.tex) · [Project repository](https://github.com/ixixi/rounded-powers-hilbert)

The paper classifies consecutive rounded powers by a threshold determined by Pisot and Salem powers. For general algebraic tuples it gives a criterion using geometric generic fibers and finitely many power tests and proves a uniform specialization statement with varying number fields and polynomials. Appendix A describes the finite computations and the scope of formal verification.

## Lean

The main theorems use the five general inputs listed below. Use Lean 4.35.0 as specified in `lean-toolchain` and the mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679` pinned in `lakefile.toml`. From the project root, run

```sh
lake build
lake env lean checks/Verify.lean
```

The root import is `import RPH`. The verification file inspects declarations, proof terms and axioms. Read the hypotheses in the types when using the following results.

| Declaration | Scope |
| --- | --- |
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

- `RPH.LogForm.RegularFactorial` states that regular local rings are factorial. The application to simultaneous effective divisors for all translated coordinates is `RPH.LogForm.all_effective`.
- `RPH.Series.BranchPurity` is the local purity theorem. The checks for the Laurent normalization give `RPH.Series.purity_of_branch`.
- `RPH.Splitting.Comparison` describes the comparison of complex finite étale covers with finite permutation actions. The power map on the fundamental group and descent of all projections give `RPH.Splitting.etale_splits`.
- `Setup` and `RPH.VojtaUse.Truncated` give the geometric and arithmetic setup and the truncated height inequality. This build includes the [original definitions](vendor/vojta/README.md) with their [license](vendor/vojta/LICENSE). It verifies the degree-one application and the vanishing of the truncated term.

The parameter sequence on a single smooth model has sublinear height for every fixed projective embedding by `RPH.ModelHeight.parameter_points`. Its agreement with the projected points is `RPH.ModelHeight.OverBase.projected_points`. The common smooth parameter model and its map from the resolved cover are used in `RPH.ModelHeight.pole_bound_over_base`. The proof constructs the simultaneous normalization map, the pullback of the product of coordinate bundles, independent sections of bounded total degree, the interior Jacobian comparison and the pullbacks of both pole corrections. It yields `RPH.Main.uniform_over_base` and `RPH.Main.tuple_over_base`. The logarithmic canonical bundle and the first auxiliary line have explicit rational frames. The local equations, the comparison of norms and the pole bound are `RPH.ModelHeight.Cover.logarithmic_model` and `RPH.ModelHeight.pole_bound_of_divisors`. For arbitrary finite extensions, `RPH.Main.etale_of_points` starts with lifted points on an affine chart. The separate argument in Section 7, including the product over embeddings, the volume estimate and local factor bounds, is `RPH.Main.by_conjugates`.

For the product of the coordinate bundles, `RPH.ModelHeight.OverBase.height_identity` computes the height from the generating pairs. `RPH.ModelHeight.OverBase.height_comparison` compares it with the three projective heights on the lifted sequence. `RPH.ModelHeight.Cover.outside_poles` uses the local height of the pole divisor at the same centers of reduction for both inequalities. `RPH.ModelHeight.pole_bound_three_heights` combines the two steps. Its applications are `RPH.Main.uniform_by_heights`, `RPH.Main.tuple_by_heights`, `RPH.Main.by_heights` and `RPH.Main.joint_by_heights`. The last two also use the full torus image in the necessity argument.

The proofs include the direct algebraic arguments over any field of characteristic zero for the three power-sum families in Section 8 and the diagonal argument for the generic direct product in Section 9. The alternative arguments using complex monodromy include critical-value separation, complex coverings of punctured lines, generators for their fundamental groups and the finite permutation calculations. For the three ordered covers, `RPH.Ordered.Family.free_loop`, `product_loop` and `pair_loop` lift the same based loop on every sheet. Along each path the fixed coefficients leave an algebraic Laurent expression only finitely many possible values. This gives the relative algebraic closedness tests in `RPH.Ordered.tests`. For simultaneous shifts, `RPH.GroupComparison.monodromy` compares the complex and algebraic actions. The data over a finitely generated field in `RPH.Ordered.SmallField.systems` and `RPH.Ordered.SmallField.compare_covers` preserve the chosen product and the equations of the open sets. For the three localized geometric generic fibers, `RPH.Ordered.Geometric.tests` uses transitivity to rule out nontrivial idempotents on the ordered covers. This gives `RPH.Main.by_connectedness` and `RPH.Main.joint_by_connectedness`. The algebraic arguments also give a polynomial expression for the same integral multiple in `RPH.FreeClosure.product_ring` and `RPH.FreeClosure.pair_ring`. The root substitution gives a finite field extension in `RPH.Joint.finite_model`. The proofs by direct comparison of embeddings reach the threshold and the simultaneous direct product in `RPH.Main.by_monodromy` and `RPH.Main.joint_by_monodromy` with the same five inputs.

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

## AI assistance

AI tools assisted with proof development and checking, preparation of the English manuscript, Lean formalization and the finite computations.
