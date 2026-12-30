module

public import RPHInputs.Results
public import Lean
public meta import Lean

@[expose] public section


/-! Check applications without editing the source declarations.
For each constant, retain the original binder or supply the named proof.
The resulting terms consist only of ordinary function applications and lambdas.
Every specialization is separately elaborated as a theorem. -/

open Lean Meta Elab Term
namespace RPH.Recheck

private meta def evidence (d : Expr) : MetaM (Option Expr) := do
  if d.isAppOfArity ``RPH.Moving.FixedST 3 then
    return some (mkAppN (mkConst ``RPH.Specialization.fixed) d.getAppArgs)
  if d.isConstOf ``RPH.Series.BranchPurity then return some (mkConst ``RPH.Final.proofP)
  if d.isConstOf ``RPH.Splitting.Comparison then return some (mkConst ``RPH.Final.proofC)
  if d.isConstOf ``OAI.NumberTheory.Vojta.Setup then return some (mkConst ``RPH.Final.proofS)
  if d.isConstOf ``RPH.VojtaUse.Truncated then return some (mkConst ``RPH.Final.proofV)
  if d.isConstOf ``RPH.LogForm.RegularFactorial then return some (mkConst ``RPH.Final.proofF)
  return none

private meta partial def applyInputs (term type : Expr) : MetaM (Expr × Expr) := do
  match type with
  | .forallE nm domain body info =>
    if let some pf ← evidence domain then
      return ← applyInputs (mkApp term pf) (body.instantiate1 pf)
    withLocalDecl nm info domain fun x => do
      let (value, target) ← applyInputs (mkApp term x) (body.instantiate1 x)
      return (← mkLambdaFVars #[x] value, ← mkForallFVars #[x] target)
  | _ => return (term, type)

private meta def specialize (n : Name) : MetaM (Expr × Expr) := do
  let c ← mkConstWithFreshMVarLevels n
  applyInputs c (← inferType c)

elab "appliedType% " src:ident : term => return (← specialize src.getId).2
elab "application% " src:ident : term => return (← specialize src.getId).1

end RPH.Recheck

set_option maxHeartbeats 4000000

theorem RPH.Recheck.Criteria.uniform : appliedType% RPH.Criteria.uniform := @(application% RPH.Criteria.uniform)

theorem RPH.Recheck.Criteria.tuple : appliedType% RPH.Criteria.tuple := @(application% RPH.Criteria.tuple)

theorem RPH.Recheck.Criteria.independent : appliedType% RPH.Criteria.independent := @(application% RPH.Criteria.independent)

theorem RPH.Recheck.Criteria.finite_tuple : appliedType% RPH.Criteria.finite_tuple := @(application% RPH.Criteria.finite_tuple)

theorem RPH.Recheck.Criteria.threshold : appliedType% RPH.Criteria.threshold := @(application% RPH.Criteria.threshold)

theorem RPH.Recheck.Criteria.from_threshold : appliedType% RPH.Criteria.from_threshold := @(application% RPH.Criteria.from_threshold)

theorem RPH.Recheck.Criteria.gap_threshold : appliedType% RPH.Criteria.gap_threshold := @(application% RPH.Criteria.gap_threshold)

theorem RPH.Recheck.Criteria.matrix : appliedType% RPH.Criteria.matrix := @(application% RPH.Criteria.matrix)

theorem RPH.Recheck.Criteria.rational : appliedType% RPH.Criteria.rational := @(application% RPH.Criteria.rational)

theorem RPH.Recheck.Criteria.full : appliedType% RPH.Criteria.full := @(application% RPH.Criteria.full)

theorem RPH.Recheck.Criteria.quintics : appliedType% RPH.Criteria.quintics := @(application% RPH.Criteria.quintics)

theorem RPH.Recheck.Main.by_heights : appliedType% RPH.Main.by_heights := @(application% RPH.Main.by_heights)

theorem RPH.Recheck.Main.joint_by_heights : appliedType% RPH.Main.joint_by_heights := @(application% RPH.Main.joint_by_heights)

theorem RPH.Recheck.Main.uniform_by_heights : appliedType% RPH.Main.uniform_by_heights := @(application% RPH.Main.uniform_by_heights)

theorem RPH.Recheck.Main.tuple_by_heights : appliedType% RPH.Main.tuple_by_heights := @(application% RPH.Main.tuple_by_heights)

theorem RPH.Recheck.Main.by_connectedness : appliedType% RPH.Main.by_connectedness := @(application% RPH.Main.by_connectedness)

theorem RPH.Recheck.Main.joint_by_connectedness : appliedType% RPH.Main.joint_by_connectedness := @(application% RPH.Main.joint_by_connectedness)

theorem RPH.Recheck.Main.uniform_over_base : appliedType% RPH.Main.uniform_over_base := @(application% RPH.Main.uniform_over_base)

theorem RPH.Recheck.Main.tuple_over_base : appliedType% RPH.Main.tuple_over_base := @(application% RPH.Main.tuple_over_base)

theorem RPH.Recheck.ModelHeight.OverBase.jacobian_reach : appliedType% RPH.ModelHeight.OverBase.jacobian_reach := @(application% RPH.ModelHeight.OverBase.jacobian_reach)

theorem RPH.Recheck.ModelHeight.OverBase.factor_at : appliedType% RPH.ModelHeight.OverBase.factor_at := @(application% RPH.ModelHeight.OverBase.factor_at)

theorem RPH.Recheck.ModelHeight.OverBase.JacobianDecomposition.pole_equations : appliedType% RPH.ModelHeight.OverBase.JacobianDecomposition.pole_equations := @(application% RPH.ModelHeight.OverBase.JacobianDecomposition.pole_equations)

theorem RPH.Recheck.ModelHeight.OverBase.jacobian_decomposition : appliedType% RPH.ModelHeight.OverBase.jacobian_decomposition := @(application% RPH.ModelHeight.OverBase.jacobian_decomposition)

theorem RPH.Recheck.ModelHeight.OverBase.JacobianDecomposition.horizontal_mem : appliedType% RPH.ModelHeight.OverBase.JacobianDecomposition.horizontal_mem := @(application% RPH.ModelHeight.OverBase.JacobianDecomposition.horizontal_mem)

theorem RPH.Recheck.ModelHeight.exists_parameter_model : appliedType% RPH.ModelHeight.exists_parameter_model := @(application% RPH.ModelHeight.exists_parameter_model)

theorem RPH.Recheck.ModelHeight.cover_over_base_reduced : appliedType% RPH.ModelHeight.cover_over_base_reduced := @(application% RPH.ModelHeight.cover_over_base_reduced)

theorem RPH.Recheck.ModelHeight.cover_over_base : appliedType% RPH.ModelHeight.cover_over_base := @(application% RPH.ModelHeight.cover_over_base)

theorem RPH.Recheck.ModelHeight.exists_base : appliedType% RPH.ModelHeight.exists_base := @(application% RPH.ModelHeight.exists_base)

theorem RPH.Recheck.ModelHeight.add_base_graph : appliedType% RPH.ModelHeight.add_base_graph := @(application% RPH.ModelHeight.add_base_graph)

theorem RPH.Recheck.ModelHeight.smooth_model_over : appliedType% RPH.ModelHeight.smooth_model_over := @(application% RPH.ModelHeight.smooth_model_over)

theorem RPH.Recheck.ModelHeight.Cover.normalized_graph : appliedType% RPH.ModelHeight.Cover.normalized_graph := @(application% RPH.ModelHeight.Cover.normalized_graph)

theorem RPH.Recheck.ModelHeight.OverBase.simultaneous_normalization : appliedType% RPH.ModelHeight.OverBase.simultaneous_normalization := @(application% RPH.ModelHeight.OverBase.simultaneous_normalization)

theorem RPH.Recheck.ModelHeight.Cover.normalization_app : appliedType% RPH.ModelHeight.Cover.normalization_app := @(application% RPH.ModelHeight.Cover.normalization_app)

theorem RPH.Recheck.ModelHeight.Cover.normalization_iso : appliedType% RPH.ModelHeight.Cover.normalization_iso := @(application% RPH.ModelHeight.Cover.normalization_iso)

theorem RPH.Recheck.ModelHeight.Cover.factor_normalization : appliedType% RPH.ModelHeight.Cover.factor_normalization := @(application% RPH.ModelHeight.Cover.factor_normalization)

theorem RPH.Recheck.ModelHeight.OverBase.simultaneous_resolution : appliedType% RPH.ModelHeight.OverBase.simultaneous_resolution := @(application% RPH.ModelHeight.OverBase.simultaneous_resolution)

theorem RPH.Recheck.ModelHeight.parameter_points : appliedType% RPH.ModelHeight.parameter_points := @(application% RPH.ModelHeight.parameter_points)

theorem RPH.Recheck.ModelHeight.Cover.small_height : appliedType% RPH.ModelHeight.Cover.small_height := @(application% RPH.ModelHeight.Cover.small_height)

theorem RPH.Recheck.ModelHeight.OverBase.sections : appliedType% RPH.ModelHeight.OverBase.sections := @(application% RPH.ModelHeight.OverBase.sections)

theorem RPH.Recheck.ModelHeight.OverBase.section_ratio : appliedType% RPH.ModelHeight.OverBase.section_ratio := @(application% RPH.ModelHeight.OverBase.section_ratio)

theorem RPH.Recheck.ModelHeight.OverBase.auxiliary_heights : appliedType% RPH.ModelHeight.OverBase.auxiliary_heights := @(application% RPH.ModelHeight.OverBase.auxiliary_heights)

theorem RPH.Recheck.ModelHeight.OverBase.correction : appliedType% RPH.ModelHeight.OverBase.correction := @(application% RPH.ModelHeight.OverBase.correction)

theorem RPH.Recheck.ModelHeight.Family.degree_zero : appliedType% RPH.ModelHeight.Family.degree_zero := @(application% RPH.ModelHeight.Family.degree_zero)

theorem RPH.Recheck.ModelHeight.Family.degree_powers : appliedType% RPH.ModelHeight.Family.degree_powers := @(application% RPH.ModelHeight.Family.degree_powers)

theorem RPH.Recheck.ModelHeight.Family.exact_monomials : appliedType% RPH.ModelHeight.Family.exact_monomials := @(application% RPH.ModelHeight.Family.exact_monomials)

theorem RPH.Recheck.ModelHeight.Family.exact_polynomial : appliedType% RPH.ModelHeight.Family.exact_polynomial := @(application% RPH.ModelHeight.Family.exact_polynomial)

theorem RPH.Recheck.ModelHeight.OverBase.height : appliedType% RPH.ModelHeight.OverBase.height := @(application% RPH.ModelHeight.OverBase.height)

theorem RPH.Recheck.ModelHeight.OverBase.logarithmic_model : appliedType% RPH.ModelHeight.OverBase.logarithmic_model := @(application% RPH.ModelHeight.OverBase.logarithmic_model)

theorem RPH.Recheck.ModelHeight.Cover.section_bound : appliedType% RPH.ModelHeight.Cover.section_bound := @(application% RPH.ModelHeight.Cover.section_bound)

theorem RPH.Recheck.ModelHeight.Cover.chart_lower : appliedType% RPH.ModelHeight.Cover.chart_lower := @(application% RPH.ModelHeight.Cover.chart_lower)

theorem RPH.Recheck.ModelHeight.OverBase.corrected_charts : appliedType% RPH.ModelHeight.OverBase.corrected_charts := @(application% RPH.ModelHeight.OverBase.corrected_charts)

theorem RPH.Recheck.ModelHeight.OverBase.reach : appliedType% RPH.ModelHeight.OverBase.reach := @(application% RPH.ModelHeight.OverBase.reach)

theorem RPH.Recheck.ModelHeight.segre_coordinates : appliedType% RPH.ModelHeight.segre_coordinates := @(application% RPH.ModelHeight.segre_coordinates)

theorem RPH.Recheck.ModelHeight.OverBase.segre : appliedType% RPH.ModelHeight.OverBase.segre := @(application% RPH.ModelHeight.OverBase.segre)

theorem RPH.Recheck.ModelHeight.OverBase.vertical : appliedType% RPH.ModelHeight.OverBase.vertical := @(application% RPH.ModelHeight.OverBase.vertical)

theorem RPH.Recheck.Box.moving_on_subspace : appliedType% RPH.Box.moving_on_subspace := @(application% RPH.Box.moving_on_subspace)

theorem RPH.Recheck.Box.weighted_bound : appliedType% RPH.Box.weighted_bound := @(application% RPH.Box.weighted_bound)

theorem RPH.Recheck.Box.branch_criterion : appliedType% RPH.Box.branch_criterion := @(application% RPH.Box.branch_criterion)

theorem RPH.Recheck.ModelCriteria.uniform : appliedType% RPH.ModelCriteria.uniform := @(application% RPH.ModelCriteria.uniform)

theorem RPH.Recheck.ModelCriteria.tuple : appliedType% RPH.ModelCriteria.tuple := @(application% RPH.ModelCriteria.tuple)

theorem RPH.Recheck.ModelCriteria.independent : appliedType% RPH.ModelCriteria.independent := @(application% RPH.ModelCriteria.independent)

theorem RPH.Recheck.ModelCriteria.finite_tuple : appliedType% RPH.ModelCriteria.finite_tuple := @(application% RPH.ModelCriteria.finite_tuple)

theorem RPH.Recheck.ModelCriteria.threshold : appliedType% RPH.ModelCriteria.threshold := @(application% RPH.ModelCriteria.threshold)

theorem RPH.Recheck.ModelCriteria.from_threshold : appliedType% RPH.ModelCriteria.from_threshold := @(application% RPH.ModelCriteria.from_threshold)

theorem RPH.Recheck.ModelCriteria.gap_threshold : appliedType% RPH.ModelCriteria.gap_threshold := @(application% RPH.ModelCriteria.gap_threshold)

theorem RPH.Recheck.ModelCriteria.matrix : appliedType% RPH.ModelCriteria.matrix := @(application% RPH.ModelCriteria.matrix)

theorem RPH.Recheck.ModelCriteria.rational : appliedType% RPH.ModelCriteria.rational := @(application% RPH.ModelCriteria.rational)

theorem RPH.Recheck.ModelCriteria.full : appliedType% RPH.ModelCriteria.full := @(application% RPH.ModelCriteria.full)

theorem RPH.Recheck.ModelCriteria.quintics : appliedType% RPH.ModelCriteria.quintics := @(application% RPH.ModelCriteria.quintics)

theorem RPH.Recheck.ChartCriteria.uniform : appliedType% RPH.ChartCriteria.uniform := @(application% RPH.ChartCriteria.uniform)

theorem RPH.Recheck.ChartCriteria.tuple : appliedType% RPH.ChartCriteria.tuple := @(application% RPH.ChartCriteria.tuple)

theorem RPH.Recheck.ChartCriteria.independent : appliedType% RPH.ChartCriteria.independent := @(application% RPH.ChartCriteria.independent)

theorem RPH.Recheck.ChartCriteria.finite_tuple : appliedType% RPH.ChartCriteria.finite_tuple := @(application% RPH.ChartCriteria.finite_tuple)

theorem RPH.Recheck.ChartCriteria.threshold : appliedType% RPH.ChartCriteria.threshold := @(application% RPH.ChartCriteria.threshold)

theorem RPH.Recheck.ChartCriteria.from_threshold : appliedType% RPH.ChartCriteria.from_threshold := @(application% RPH.ChartCriteria.from_threshold)

theorem RPH.Recheck.ChartCriteria.gap_threshold : appliedType% RPH.ChartCriteria.gap_threshold := @(application% RPH.ChartCriteria.gap_threshold)

theorem RPH.Recheck.ChartCriteria.matrix : appliedType% RPH.ChartCriteria.matrix := @(application% RPH.ChartCriteria.matrix)

theorem RPH.Recheck.ChartCriteria.rational : appliedType% RPH.ChartCriteria.rational := @(application% RPH.ChartCriteria.rational)

theorem RPH.Recheck.ChartCriteria.full : appliedType% RPH.ChartCriteria.full := @(application% RPH.ChartCriteria.full)

theorem RPH.Recheck.ChartCriteria.quintics : appliedType% RPH.ChartCriteria.quintics := @(application% RPH.ChartCriteria.quintics)

theorem RPH.Recheck.LogCriteria.uniform : appliedType% RPH.LogCriteria.uniform := @(application% RPH.LogCriteria.uniform)

theorem RPH.Recheck.LogCriteria.tuple : appliedType% RPH.LogCriteria.tuple := @(application% RPH.LogCriteria.tuple)

theorem RPH.Recheck.LogCriteria.independent : appliedType% RPH.LogCriteria.independent := @(application% RPH.LogCriteria.independent)

theorem RPH.Recheck.LogCriteria.finite_tuple : appliedType% RPH.LogCriteria.finite_tuple := @(application% RPH.LogCriteria.finite_tuple)

theorem RPH.Recheck.LogCriteria.threshold : appliedType% RPH.LogCriteria.threshold := @(application% RPH.LogCriteria.threshold)

theorem RPH.Recheck.LogCriteria.from_threshold : appliedType% RPH.LogCriteria.from_threshold := @(application% RPH.LogCriteria.from_threshold)

theorem RPH.Recheck.LogCriteria.gap_threshold : appliedType% RPH.LogCriteria.gap_threshold := @(application% RPH.LogCriteria.gap_threshold)

theorem RPH.Recheck.LogCriteria.matrix : appliedType% RPH.LogCriteria.matrix := @(application% RPH.LogCriteria.matrix)

theorem RPH.Recheck.LogCriteria.rational : appliedType% RPH.LogCriteria.rational := @(application% RPH.LogCriteria.rational)

theorem RPH.Recheck.LogCriteria.full : appliedType% RPH.LogCriteria.full := @(application% RPH.LogCriteria.full)

theorem RPH.Recheck.LogCriteria.quintics : appliedType% RPH.LogCriteria.quintics := @(application% RPH.LogCriteria.quintics)

theorem RPH.Recheck.Coeff.nat_linear : appliedType% RPH.Coeff.nat_linear := @(application% RPH.Coeff.nat_linear)

theorem RPH.Recheck.Coeff.adjacent_criterion : appliedType% RPH.Coeff.adjacent_criterion := @(application% RPH.Coeff.adjacent_criterion)

theorem RPH.Recheck.Coeff.fractions_criterion : appliedType% RPH.Coeff.fractions_criterion := @(application% RPH.Coeff.fractions_criterion)

theorem RPH.Recheck.Coeff.rational_functions_criterion : appliedType% RPH.Coeff.rational_functions_criterion := @(application% RPH.Coeff.rational_functions_criterion)

theorem RPH.Recheck.Coeff.times_infinite_criterion : appliedType% RPH.Coeff.times_infinite_criterion := @(application% RPH.Coeff.times_infinite_criterion)

theorem RPH.Recheck.Coeff.times_finite_criterion : appliedType% RPH.Coeff.times_finite_criterion := @(application% RPH.Coeff.times_finite_criterion)

theorem RPH.Recheck.Coeff.leading_digits_criterion : appliedType% RPH.Coeff.leading_digits_criterion := @(application% RPH.Coeff.leading_digits_criterion)

theorem RPH.Recheck.Coeff.digits_exclusion_criterion : appliedType% RPH.Coeff.digits_exclusion_criterion := @(application% RPH.Coeff.digits_exclusion_criterion)

theorem RPH.Recheck.Coeff.affine_criterion : appliedType% RPH.Coeff.affine_criterion := @(application% RPH.Coeff.affine_criterion)

theorem RPH.Recheck.Coeff.quartic_frequency : appliedType% RPH.Coeff.quartic_frequency := @(application% RPH.Coeff.quartic_frequency)

theorem RPH.Recheck.Digits.decimal : appliedType% RPH.Digits.decimal := @(application% RPH.Digits.decimal)

theorem RPH.Recheck.Coeff.criterion : appliedType% RPH.Coeff.criterion := @(application% RPH.Coeff.criterion)

theorem RPH.Recheck.Coeff.frequency : appliedType% RPH.Coeff.frequency := @(application% RPH.Coeff.frequency)

theorem RPH.Recheck.Coeff.progression : appliedType% RPH.Coeff.progression := @(application% RPH.Coeff.progression)

theorem RPH.Recheck.Main.sparse_frequency : appliedType% RPH.Main.sparse_frequency := @(application% RPH.Main.sparse_frequency)

theorem RPH.Recheck.Coeff.Data.simple_primes : appliedType% RPH.Coeff.Data.simple_primes := @(application% RPH.Coeff.Data.simple_primes)

theorem RPH.Recheck.Coeff.simple_primes : appliedType% RPH.Coeff.simple_primes := @(application% RPH.Coeff.simple_primes)

theorem RPH.Recheck.Coeff.Data.simple_full : appliedType% RPH.Coeff.Data.simple_full := @(application% RPH.Coeff.Data.simple_full)

theorem RPH.Recheck.Coeff.simple_infinite : appliedType% RPH.Coeff.simple_infinite := @(application% RPH.Coeff.simple_infinite)

theorem RPH.Recheck.Main.laurent_result : appliedType% RPH.Main.laurent_result := @(application% RPH.Main.laurent_result)

theorem RPH.Recheck.Main.laurent_seed_result : appliedType% RPH.Main.laurent_seed_result := @(application% RPH.Main.laurent_seed_result)

theorem RPH.Recheck.Main.laurent_finite : appliedType% RPH.Main.laurent_finite := @(application% RPH.Main.laurent_finite)

theorem RPH.Recheck.Main.laurent_subunions : appliedType% RPH.Main.laurent_subunions := @(application% RPH.Main.laurent_subunions)

theorem RPH.Recheck.Coeff.no_exceptional : appliedType% RPH.Coeff.no_exceptional := @(application% RPH.Coeff.no_exceptional)

theorem RPH.Recheck.Coeff.uniform_passes : appliedType% RPH.Coeff.uniform_passes := @(application% RPH.Coeff.uniform_passes)

theorem RPH.Recheck.Disc.fixed_infinite : appliedType% RPH.Disc.fixed_infinite := @(application% RPH.Disc.fixed_infinite)

theorem RPH.Recheck.Disc.fields : appliedType% RPH.Disc.fields := @(application% RPH.Disc.fields)

theorem RPH.Recheck.Disc.quintics : appliedType% RPH.Disc.quintics := @(application% RPH.Disc.quintics)

theorem RPH.Recheck.ChartCriteria.positive : appliedType% RPH.ChartCriteria.positive := @(application% RPH.ChartCriteria.positive)

theorem RPH.Recheck.ChartCriteria.one_criterion : appliedType% RPH.ChartCriteria.one_criterion := @(application% RPH.ChartCriteria.one_criterion)

theorem RPH.Recheck.ChartCriteria.examples : appliedType% RPH.ChartCriteria.examples := @(application% RPH.ChartCriteria.examples)

theorem RPH.Recheck.Edge.one_criterion : appliedType% RPH.Edge.one_criterion := @(application% RPH.Edge.one_criterion)

theorem RPH.Recheck.Coeff.quartic_frequency_by_conjugate : appliedType% RPH.Coeff.quartic_frequency_by_conjugate := @(application% RPH.Coeff.quartic_frequency_by_conjugate)

theorem RPH.Recheck.Main.by_conjugatesAt : appliedType% RPH.Main.by_conjugatesAt := @(application% RPH.Main.by_conjugatesAt)

theorem RPH.Recheck.Main.by_conjugates_irreducibleAt : appliedType% RPH.Main.by_conjugates_irreducibleAt := @(application% RPH.Main.by_conjugates_irreducibleAt)

theorem RPH.Recheck.Main.rational_roots_eventuallyAt : appliedType% RPH.Main.rational_roots_eventuallyAt := @(application% RPH.Main.rational_roots_eventuallyAt)

theorem RPH.Recheck.Main.moving_roots_eventuallyAt : appliedType% RPH.Main.moving_roots_eventuallyAt := @(application% RPH.Main.moving_roots_eventuallyAt)

theorem RPH.Recheck.Main.by_conjugates : appliedType% RPH.Main.by_conjugates := @(application% RPH.Main.by_conjugates)

theorem RPH.Recheck.Specialization.fixed : appliedType% RPH.Specialization.fixed := @(application% RPH.Specialization.fixed)

theorem RPH.Recheck.GapBinet.fibonacci_below : appliedType% RPH.GapBinet.fibonacci_below := @(application% RPH.GapBinet.fibonacci_below)

theorem RPH.Recheck.GapBinet.quadratic_boundary : appliedType% RPH.GapBinet.quadratic_boundary := @(application% RPH.GapBinet.quadratic_boundary)

theorem RPH.Recheck.SimplePrime.Gap.off_estimates : appliedType% RPH.SimplePrime.Gap.off_estimates := @(application% RPH.SimplePrime.Gap.off_estimates)

theorem RPH.Recheck.SimplePrime.Gap.off_multiples : appliedType% RPH.SimplePrime.Gap.off_multiples := @(application% RPH.SimplePrime.Gap.off_multiples)

theorem RPH.Recheck.GenericAlgebraic.rational_parameters : appliedType% RPH.GenericAlgebraic.rational_parameters := @(application% RPH.GenericAlgebraic.rational_parameters)

theorem RPH.Recheck.GenericApplications.generic_rows : appliedType% RPH.GenericApplications.generic_rows := @(application% RPH.GenericApplications.generic_rows)

theorem RPH.Recheck.GenericApplications.generic_subsequence : appliedType% RPH.GenericApplications.generic_subsequence := @(application% RPH.GenericApplications.generic_subsequence)

theorem RPH.Recheck.GenericApplications.shifted_parameters : appliedType% RPH.GenericApplications.shifted_parameters := @(application% RPH.GenericApplications.shifted_parameters)

theorem RPH.Recheck.GenericBounds.translated_nonzero : appliedType% RPH.GenericBounds.translated_nonzero := @(application% RPH.GenericBounds.translated_nonzero)

theorem RPH.Recheck.GenericBounds.local_upper : appliedType% RPH.GenericBounds.local_upper := @(application% RPH.GenericBounds.local_upper)

theorem RPH.Recheck.GenericDominance.small_parameters : appliedType% RPH.GenericDominance.small_parameters := @(application% RPH.GenericDominance.small_parameters)

theorem RPH.Recheck.GenericGerms.stable_moving : appliedType% RPH.GenericGerms.stable_moving := @(application% RPH.GenericGerms.stable_moving)

theorem RPH.Recheck.GenericIndependence.torus_independent : appliedType% RPH.GenericIndependence.torus_independent := @(application% RPH.GenericIndependence.torus_independent)

theorem RPH.Recheck.GenericIndependence.zero_layer : appliedType% RPH.GenericIndependence.zero_layer := @(application% RPH.GenericIndependence.zero_layer)

theorem RPH.Recheck.GenericIndependence.box_moving : appliedType% RPH.GenericIndependence.box_moving := @(application% RPH.GenericIndependence.box_moving)

theorem RPH.Recheck.GenericIndependence.stable_independent : appliedType% RPH.GenericIndependence.stable_independent := @(application% RPH.GenericIndependence.stable_independent)

theorem RPH.Recheck.GenericLinear.vanishing_rows : appliedType% RPH.GenericLinear.vanishing_rows := @(application% RPH.GenericLinear.vanishing_rows)

theorem RPH.Recheck.GenericLinear.linear_nonzero : appliedType% RPH.GenericLinear.linear_nonzero := @(application% RPH.GenericLinear.linear_nonzero)

theorem RPH.Recheck.GenericLocal.parameter_sum : appliedType% RPH.GenericLocal.parameter_sum := @(application% RPH.GenericLocal.parameter_sum)

theorem RPH.Recheck.GenericLocal.all_rows : appliedType% RPH.GenericLocal.all_rows := @(application% RPH.GenericLocal.all_rows)

theorem RPH.Recheck.GenericLocal.local_bound : appliedType% RPH.GenericLocal.local_bound := @(application% RPH.GenericLocal.local_bound)

theorem RPH.Recheck.GenericLocal.growing_zero : appliedType% RPH.GenericLocal.growing_zero := @(application% RPH.GenericLocal.growing_zero)

theorem RPH.Recheck.GenericObservations.observed_upper : appliedType% RPH.GenericObservations.observed_upper := @(application% RPH.GenericObservations.observed_upper)

theorem RPH.Recheck.GenericPositive.impossible_moving : appliedType% RPH.GenericPositive.impossible_moving := @(application% RPH.GenericPositive.impossible_moving)

theorem RPH.Recheck.GenericTorus.exchange_powers : appliedType% RPH.GenericTorus.exchange_powers := @(application% RPH.GenericTorus.exchange_powers)

theorem RPH.Recheck.GenericTorus.sum_nonzero : appliedType% RPH.GenericTorus.sum_nonzero := @(application% RPH.GenericTorus.sum_nonzero)

theorem RPH.Recheck.Genericity.nonzero : appliedType% RPH.Genericity.nonzero := @(application% RPH.Genericity.nonzero)

theorem RPH.Recheck.Genericity.parameter_nonzero : appliedType% RPH.Genericity.parameter_nonzero := @(application% RPH.Genericity.parameter_nonzero)

theorem RPH.Recheck.Covers.tuple : appliedType% RPH.Covers.tuple := @(application% RPH.Covers.tuple)

theorem RPH.Recheck.Covers.full : appliedType% RPH.Covers.full := @(application% RPH.Covers.full)

theorem RPH.Recheck.Covers.threshold : appliedType% RPH.Covers.threshold := @(application% RPH.Covers.threshold)

theorem RPH.Recheck.ModelHeight.big_of_sections : appliedType% RPH.ModelHeight.big_of_sections := @(application% RPH.ModelHeight.big_of_sections)

theorem RPH.Recheck.ModelHeight.exists_big_cover : appliedType% RPH.ModelHeight.exists_big_cover := @(application% RPH.ModelHeight.exists_big_cover)

theorem RPH.Recheck.ModelHeight.pole_bound_of_log_sections : appliedType% RPH.ModelHeight.pole_bound_of_log_sections := @(application% RPH.ModelHeight.pole_bound_of_log_sections)

theorem RPH.Recheck.ModelHeight.Cover.big_of_coordinates : appliedType% RPH.ModelHeight.Cover.big_of_coordinates := @(application% RPH.ModelHeight.Cover.big_of_coordinates)

theorem RPH.Recheck.ModelHeight.Cover.big_of_generating_ratios : appliedType% RPH.ModelHeight.Cover.big_of_generating_ratios := @(application% RPH.ModelHeight.Cover.big_of_generating_ratios)

theorem RPH.Recheck.ModelHeight.Cover.big_and_integral_generators : appliedType% RPH.ModelHeight.Cover.big_and_integral_generators := @(application% RPH.ModelHeight.Cover.big_and_integral_generators)

theorem RPH.Recheck.ModelHeight.Fibre.affine_frame : appliedType% RPH.ModelHeight.Fibre.affine_frame := @(application% RPH.ModelHeight.Fibre.affine_frame)

theorem RPH.Recheck.ModelHeight.Cover.integral_of_frame : appliedType% RPH.ModelHeight.Cover.integral_of_frame := @(application% RPH.ModelHeight.Cover.integral_of_frame)

theorem RPH.Recheck.ModelHeight.Cover.big_and_integral_of_frame : appliedType% RPH.ModelHeight.Cover.big_and_integral_of_frame := @(application% RPH.ModelHeight.Cover.big_and_integral_of_frame)

theorem RPH.Recheck.ModelHeight.big_of_algebraic_ratios : appliedType% RPH.ModelHeight.big_of_algebraic_ratios := @(application% RPH.ModelHeight.big_of_algebraic_ratios)

theorem RPH.Recheck.ModelHeight.big_of_affine_generators : appliedType% RPH.ModelHeight.big_of_affine_generators := @(application% RPH.ModelHeight.big_of_affine_generators)

theorem RPH.Recheck.ModelHeight.big_of_ratios : appliedType% RPH.ModelHeight.big_of_ratios := @(application% RPH.ModelHeight.big_of_ratios)

theorem RPH.Recheck.ModelHeight.Fibre.generates_near : appliedType% RPH.ModelHeight.Fibre.generates_near := @(application% RPH.ModelHeight.Fibre.generates_near)

theorem RPH.Recheck.ModelHeight.Cover.integral_near : appliedType% RPH.ModelHeight.Cover.integral_near := @(application% RPH.ModelHeight.Cover.integral_near)

theorem RPH.Recheck.ModelHeight.Cover.big_and_integral_near : appliedType% RPH.ModelHeight.Cover.big_and_integral_near := @(application% RPH.ModelHeight.Cover.big_and_integral_near)

theorem RPH.Recheck.ModelHeight.tensor_generates : appliedType% RPH.ModelHeight.tensor_generates := @(application% RPH.ModelHeight.tensor_generates)

theorem RPH.Recheck.ModelHeight.big_of_total_ratios : appliedType% RPH.ModelHeight.big_of_total_ratios := @(application% RPH.ModelHeight.big_of_total_ratios)

theorem RPH.Recheck.ModelHeight.OverBase.bounded_target_bundle : appliedType% RPH.ModelHeight.OverBase.bounded_target_bundle := @(application% RPH.ModelHeight.OverBase.bounded_target_bundle)

theorem RPH.Recheck.ModelHeight.pole_bound_three_heights : appliedType% RPH.ModelHeight.pole_bound_three_heights := @(application% RPH.ModelHeight.pole_bound_three_heights)

theorem RPH.Recheck.ModelHeight.Cover.normalize_with_height : appliedType% RPH.ModelHeight.Cover.normalize_with_height := @(application% RPH.ModelHeight.Cover.normalize_with_height)

theorem RPH.Recheck.ModelHeight.pulled_coordinates_height : appliedType% RPH.ModelHeight.pulled_coordinates_height := @(application% RPH.ModelHeight.pulled_coordinates_height)

theorem RPH.Recheck.ModelHeight.OverBase.target_bundle_height : appliedType% RPH.ModelHeight.OverBase.target_bundle_height := @(application% RPH.ModelHeight.OverBase.target_bundle_height)

theorem RPH.Recheck.ModelHeight.conclusion_of_height_bound : appliedType% RPH.ModelHeight.conclusion_of_height_bound := @(application% RPH.ModelHeight.conclusion_of_height_bound)

theorem RPH.Recheck.ModelHeight.OverBase.bounded_specialization : appliedType% RPH.ModelHeight.OverBase.bounded_specialization := @(application% RPH.ModelHeight.OverBase.bounded_specialization)

theorem RPH.Recheck.ModelHeight.HeightBound.single : appliedType% RPH.ModelHeight.HeightBound.single := @(application% RPH.ModelHeight.HeightBound.single)

theorem RPH.Recheck.ModelHeight.HeightBound.insert : appliedType% RPH.ModelHeight.HeightBound.insert := @(application% RPH.ModelHeight.HeightBound.insert)

theorem RPH.Recheck.ModelHeight.HeightBound.product : appliedType% RPH.ModelHeight.HeightBound.product := @(application% RPH.ModelHeight.HeightBound.product)

theorem RPH.Recheck.ModelHeight.OverBase.jacobian_poles : appliedType% RPH.ModelHeight.OverBase.jacobian_poles := @(application% RPH.ModelHeight.OverBase.jacobian_poles)

theorem RPH.Recheck.Series.liftAt : appliedType% RPH.Series.liftAt := @(application% RPH.Series.liftAt)

theorem RPH.Recheck.Series.uniformAt : appliedType% RPH.Series.uniformAt := @(application% RPH.Series.uniformAt)

theorem RPH.Recheck.Series.lift : appliedType% RPH.Series.lift := @(application% RPH.Series.lift)

theorem RPH.Recheck.Series.uniform : appliedType% RPH.Series.uniform := @(application% RPH.Series.uniform)

theorem RPH.Recheck.Main.bounded_result : appliedType% RPH.Main.bounded_result := @(application% RPH.Main.bounded_result)

theorem RPH.Recheck.Main.local_uniform : appliedType% RPH.Main.local_uniform := @(application% RPH.Main.local_uniform)

theorem RPH.Recheck.Main.local_tuple : appliedType% RPH.Main.local_tuple := @(application% RPH.Main.local_tuple)

theorem RPH.Recheck.Main.local_residue : appliedType% RPH.Main.local_residue := @(application% RPH.Main.local_residue)

theorem RPH.Recheck.Main.local_union : appliedType% RPH.Main.local_union := @(application% RPH.Main.local_union)

theorem RPH.Recheck.Main.local_frequency : appliedType% RPH.Main.local_frequency := @(application% RPH.Main.local_frequency)

theorem RPH.Recheck.Main.power_frequency : appliedType% RPH.Main.power_frequency := @(application% RPH.Main.power_frequency)

theorem RPH.Recheck.Main.laurent_progression : appliedType% RPH.Main.laurent_progression := @(application% RPH.Main.laurent_progression)

theorem RPH.Recheck.Main.local_finite : appliedType% RPH.Main.local_finite := @(application% RPH.Main.local_finite)

theorem RPH.Recheck.LogForm.equation_coherent : appliedType% RPH.LogForm.equation_coherent := @(application% RPH.LogForm.equation_coherent)

theorem RPH.Recheck.LogForm.all_effective : appliedType% RPH.LogForm.all_effective := @(application% RPH.LogForm.all_effective)

theorem RPH.Recheck.LogForm.regular_equations : appliedType% RPH.LogForm.regular_equations := @(application% RPH.LogForm.regular_equations)

theorem RPH.Recheck.LogForm.frame_at : appliedType% RPH.LogForm.frame_at := @(application% RPH.LogForm.frame_at)

theorem RPH.Recheck.LogForm.finite_frames : appliedType% RPH.LogForm.finite_frames := @(application% RPH.LogForm.finite_frames)

theorem RPH.Recheck.LogForm.base_sections : appliedType% RPH.LogForm.base_sections := @(application% RPH.LogForm.base_sections)

theorem RPH.Recheck.LogForm.boundary_frame : appliedType% RPH.LogForm.boundary_frame := @(application% RPH.LogForm.boundary_frame)

theorem RPH.Recheck.LogForm.localized_log : appliedType% RPH.LogForm.localized_log := @(application% RPH.LogForm.localized_log)

theorem RPH.Recheck.LogForm.fixed_form : appliedType% RPH.LogForm.fixed_form := @(application% RPH.LogForm.fixed_form)

theorem RPH.Recheck.LogForm.coherent_bases : appliedType% RPH.LogForm.coherent_bases := @(application% RPH.LogForm.coherent_bases)

theorem RPH.Recheck.LogForm.log_frame : appliedType% RPH.LogForm.log_frame := @(application% RPH.LogForm.log_frame)

theorem RPH.Recheck.ModelHeight.Cover.EnlargedPair.realizes : appliedType% RPH.ModelHeight.Cover.EnlargedPair.realizes := @(application% RPH.ModelHeight.Cover.EnlargedPair.realizes)

theorem RPH.Recheck.ModelHeight.Cover.ExactPair.enlarge : appliedType% RPH.ModelHeight.Cover.ExactPair.enlarge := @(application% RPH.ModelHeight.Cover.ExactPair.enlarge)

theorem RPH.Recheck.ModelHeight.Cover.transfer_log_frame : appliedType% RPH.ModelHeight.Cover.transfer_log_frame := @(application% RPH.ModelHeight.Cover.transfer_log_frame)

theorem RPH.Recheck.ModelHeight.Cover.boundary_divides : appliedType% RPH.ModelHeight.Cover.boundary_divides := @(application% RPH.ModelHeight.Cover.boundary_divides)

theorem RPH.Recheck.ModelHeight.Cover.RationalFrame.generic_ne : appliedType% RPH.ModelHeight.Cover.RationalFrame.generic_ne := @(application% RPH.ModelHeight.Cover.RationalFrame.generic_ne)

theorem RPH.Recheck.ModelHeight.Cover.local_frame_at : appliedType% RPH.ModelHeight.Cover.local_frame_at := @(application% RPH.ModelHeight.Cover.local_frame_at)

theorem RPH.Recheck.ModelHeight.Cover.tensor_frame_scalar : appliedType% RPH.ModelHeight.Cover.tensor_frame_scalar := @(application% RPH.ModelHeight.Cover.tensor_frame_scalar)

theorem RPH.Recheck.LogForm.chart_cartier : appliedType% RPH.LogForm.chart_cartier := @(application% RPH.LogForm.chart_cartier)

theorem RPH.Recheck.LogForm.canonical_generators : appliedType% RPH.LogForm.canonical_generators := @(application% RPH.LogForm.canonical_generators)

theorem RPH.Recheck.LogForm.exact_log_frame : appliedType% RPH.LogForm.exact_log_frame := @(application% RPH.LogForm.exact_log_frame)

theorem RPH.Recheck.LogForm.log_divisors : appliedType% RPH.LogForm.log_divisors := @(application% RPH.LogForm.log_divisors)

theorem RPH.Recheck.LogForm.exact_top : appliedType% RPH.LogForm.exact_top := @(application% RPH.LogForm.exact_top)

-- Keep both local-ring and domain assumptions of the source.
set_option linter.overlappingInstances false in
theorem RPH.Recheck.LogForm.prime_parameter : appliedType% RPH.LogForm.prime_parameter := @(application% RPH.LogForm.prime_parameter)

-- Keep both local-ring and domain assumptions of the source.
set_option linter.overlappingInstances false in
theorem RPH.Recheck.LogForm.crossing_parameters : appliedType% RPH.LogForm.crossing_parameters := @(application% RPH.LogForm.crossing_parameters)

theorem RPH.Recheck.LogForm.horizontal_adapted : appliedType% RPH.LogForm.horizontal_adapted := @(application% RPH.LogForm.horizontal_adapted)

theorem RPH.Recheck.LogForm.sections_of_frames : appliedType% RPH.LogForm.sections_of_frames := @(application% RPH.LogForm.sections_of_frames)

-- Keep both local-ring and domain assumptions of the source.
set_option linter.overlappingInstances false in
theorem RPH.Recheck.LogForm.interior_parameters : appliedType% RPH.LogForm.interior_parameters := @(application% RPH.LogForm.interior_parameters)

theorem RPH.Recheck.LogForm.data_at : appliedType% RPH.LogForm.data_at := @(application% RPH.LogForm.data_at)

theorem RPH.Recheck.LogForm.local_bases : appliedType% RPH.LogForm.local_bases := @(application% RPH.LogForm.local_bases)

theorem RPH.Recheck.LogForm.frame_of_value : appliedType% RPH.LogForm.frame_of_value := @(application% RPH.LogForm.frame_of_value)

theorem RPH.Recheck.LogForm.rational_top : appliedType% RPH.LogForm.rational_top := @(application% RPH.LogForm.rational_top)

theorem RPH.Recheck.LogForm.log_of_models : appliedType% RPH.LogForm.log_of_models := @(application% RPH.LogForm.log_of_models)

theorem RPH.Recheck.LogForm.pole_of_models : appliedType% RPH.LogForm.pole_of_models := @(application% RPH.LogForm.pole_of_models)

theorem RPH.Recheck.LogForm.regular_stalk : appliedType% RPH.LogForm.regular_stalk := @(application% RPH.LogForm.regular_stalk)

theorem RPH.Recheck.LogForm.normal_open : appliedType% RPH.LogForm.normal_open := @(application% RPH.LogForm.normal_open)

theorem RPH.Recheck.LogForm.j_near : appliedType% RPH.LogForm.j_near := @(application% RPH.LogForm.j_near)

theorem RPH.Recheck.LogForm.chart_near : appliedType% RPH.LogForm.chart_near := @(application% RPH.LogForm.chart_near)

theorem RPH.Recheck.Main.uniform : appliedType% RPH.Main.uniform := @(application% RPH.Main.uniform)

theorem RPH.Recheck.Main.tuple : appliedType% RPH.Main.tuple := @(application% RPH.Main.tuple)

theorem RPH.Recheck.Main.independent : appliedType% RPH.Main.independent := @(application% RPH.Main.independent)

theorem RPH.Recheck.Main.finite_tuple : appliedType% RPH.Main.finite_tuple := @(application% RPH.Main.finite_tuple)

theorem RPH.Recheck.Main.threshold : appliedType% RPH.Main.threshold := @(application% RPH.Main.threshold)

theorem RPH.Recheck.Main.from_threshold : appliedType% RPH.Main.from_threshold := @(application% RPH.Main.from_threshold)

theorem RPH.Recheck.Main.gap_threshold : appliedType% RPH.Main.gap_threshold := @(application% RPH.Main.gap_threshold)

theorem RPH.Recheck.Main.matrix : appliedType% RPH.Main.matrix := @(application% RPH.Main.matrix)

theorem RPH.Recheck.Main.rational : appliedType% RPH.Main.rational := @(application% RPH.Main.rational)

theorem RPH.Recheck.Main.full : appliedType% RPH.Main.full := @(application% RPH.Main.full)

theorem RPH.Recheck.Main.quintics : appliedType% RPH.Main.quintics := @(application% RPH.Main.quintics)

theorem RPH.Recheck.Main.transition : appliedType% RPH.Main.transition := @(application% RPH.Main.transition)

theorem RPH.Recheck.Main.power_tuple : appliedType% RPH.Main.power_tuple := @(application% RPH.Main.power_tuple)

theorem RPH.Recheck.Main.tuple_exists : appliedType% RPH.Main.tuple_exists := @(application% RPH.Main.tuple_exists)

theorem RPH.Recheck.Main.positive : appliedType% RPH.Main.positive := @(application% RPH.Main.positive)

theorem RPH.Recheck.Main.one_criterion : appliedType% RPH.Main.one_criterion := @(application% RPH.Main.one_criterion)

theorem RPH.Recheck.Main.examples : appliedType% RPH.Main.examples := @(application% RPH.Main.examples)

theorem RPH.Recheck.Main.etale : appliedType% RPH.Main.etale := @(application% RPH.Main.etale)

theorem RPH.Recheck.Main.etale_of_points : appliedType% RPH.Main.etale_of_points := @(application% RPH.Main.etale_of_points)

theorem RPH.Recheck.Coeff.Data.simple_primes_on_good_of_boundedDiff : appliedType% RPH.Coeff.Data.simple_primes_on_good_of_boundedDiff := @(application% RPH.Coeff.Data.simple_primes_on_good_of_boundedDiff)

theorem RPH.Recheck.ModelHeight.charts_for : appliedType% RPH.ModelHeight.charts_for := @(application% RPH.ModelHeight.charts_for)

theorem RPH.Recheck.ModelHeight.pole_bound_over_base : appliedType% RPH.ModelHeight.pole_bound_over_base := @(application% RPH.ModelHeight.pole_bound_over_base)

theorem RPH.Recheck.ModelHeight.OverBase.target_big : appliedType% RPH.ModelHeight.OverBase.target_big := @(application% RPH.ModelHeight.OverBase.target_big)

theorem RPH.Recheck.ModelHeight.OverBase.target_bundle : appliedType% RPH.ModelHeight.OverBase.target_bundle := @(application% RPH.ModelHeight.OverBase.target_bundle)

theorem RPH.Recheck.ModelHeight.OverBase.chart_of_over : appliedType% RPH.ModelHeight.OverBase.chart_of_over := @(application% RPH.ModelHeight.OverBase.chart_of_over)

theorem RPH.Recheck.ModelHeight.Cover.normalize_source : appliedType% RPH.ModelHeight.Cover.normalize_source := @(application% RPH.ModelHeight.Cover.normalize_source)

theorem RPH.Recheck.ModelHeight.pulled_coordinates : appliedType% RPH.ModelHeight.pulled_coordinates := @(application% RPH.ModelHeight.pulled_coordinates)

theorem RPH.Recheck.ModelHeight.product_family : appliedType% RPH.ModelHeight.product_family := @(application% RPH.ModelHeight.product_family)

theorem RPH.Recheck.ModelHeight.Family.augment : appliedType% RPH.ModelHeight.Family.augment := @(application% RPH.ModelHeight.Family.augment)

theorem RPH.Recheck.ModelHeight.Cover.arithmetic_form : appliedType% RPH.ModelHeight.Cover.arithmetic_form := @(application% RPH.ModelHeight.Cover.arithmetic_form)

theorem RPH.Recheck.ModelHeight.Cover.selected_integral : appliedType% RPH.ModelHeight.Cover.selected_integral := @(application% RPH.ModelHeight.Cover.selected_integral)

theorem RPH.Recheck.ModelHeight.Cover.integral_correction : appliedType% RPH.ModelHeight.Cover.integral_correction := @(application% RPH.ModelHeight.Cover.integral_correction)

theorem RPH.Recheck.ModelHeight.Cover.arch_control : appliedType% RPH.ModelHeight.Cover.arch_control := @(application% RPH.ModelHeight.Cover.arch_control)

theorem RPH.Recheck.ModelHeight.arithmetic : appliedType% RPH.ModelHeight.arithmetic := @(application% RPH.ModelHeight.arithmetic)

theorem RPH.Recheck.ModelHeight.Cover.auxiliary_sections : appliedType% RPH.ModelHeight.Cover.auxiliary_sections := @(application% RPH.ModelHeight.Cover.auxiliary_sections)

theorem RPH.Recheck.ModelHeight.Cover.square_frame : appliedType% RPH.ModelHeight.Cover.square_frame := @(application% RPH.ModelHeight.Cover.square_frame)

theorem RPH.Recheck.ModelHeight.add_graph : appliedType% RPH.ModelHeight.add_graph := @(application% RPH.ModelHeight.add_graph)

theorem RPH.Recheck.ModelHeight.add_graphs : appliedType% RPH.ModelHeight.add_graphs := @(application% RPH.ModelHeight.add_graphs)

theorem RPH.Recheck.ModelHeight.log_comparison : appliedType% RPH.ModelHeight.log_comparison := @(application% RPH.ModelHeight.log_comparison)

theorem RPH.Recheck.ModelHeight.branch_log_sections : appliedType% RPH.ModelHeight.branch_log_sections := @(application% RPH.ModelHeight.branch_log_sections)

theorem RPH.Recheck.ModelHeight.pole_bound_of_geometry : appliedType% RPH.ModelHeight.pole_bound_of_geometry := @(application% RPH.ModelHeight.pole_bound_of_geometry)

theorem RPH.Recheck.ModelHeight.conclusion : appliedType% RPH.ModelHeight.conclusion := @(application% RPH.ModelHeight.conclusion)

theorem RPH.Recheck.ModelHeight.Cover.correction : appliedType% RPH.ModelHeight.Cover.correction := @(application% RPH.ModelHeight.Cover.correction)

theorem RPH.Recheck.ModelHeight.Cover.corrections : appliedType% RPH.ModelHeight.Cover.corrections := @(application% RPH.ModelHeight.Cover.corrections)

theorem RPH.Recheck.ModelHeight.cover_extra : appliedType% RPH.ModelHeight.cover_extra := @(application% RPH.ModelHeight.cover_extra)

theorem RPH.Recheck.ModelHeight.cover : appliedType% RPH.ModelHeight.cover := @(application% RPH.ModelHeight.cover)

theorem RPH.Recheck.ModelHeight.pole_bound : appliedType% RPH.ModelHeight.pole_bound := @(application% RPH.ModelHeight.pole_bound)

theorem RPH.Recheck.ModelHeight.Cover.logarithmic_model : appliedType% RPH.ModelHeight.Cover.logarithmic_model := @(application% RPH.ModelHeight.Cover.logarithmic_model)

theorem RPH.Recheck.ModelHeight.comparison_of_exact : appliedType% RPH.ModelHeight.comparison_of_exact := @(application% RPH.ModelHeight.comparison_of_exact)

theorem RPH.Recheck.ModelHeight.log_of_divisors : appliedType% RPH.ModelHeight.log_of_divisors := @(application% RPH.ModelHeight.log_of_divisors)

theorem RPH.Recheck.ModelHeight.pole_bound_of_divisors : appliedType% RPH.ModelHeight.pole_bound_of_divisors := @(application% RPH.ModelHeight.pole_bound_of_divisors)

theorem RPH.Recheck.ModelHeight.base_bound : appliedType% RPH.ModelHeight.base_bound := @(application% RPH.ModelHeight.base_bound)

theorem RPH.Recheck.ModelHeight.ample_bound : appliedType% RPH.ModelHeight.ample_bound := @(application% RPH.ModelHeight.ample_bound)

theorem RPH.Recheck.ModelHeight.Metric.finite_maximum : appliedType% RPH.ModelHeight.Metric.finite_maximum := @(application% RPH.ModelHeight.Metric.finite_maximum)

theorem RPH.Recheck.ModelHeight.Metric.maximum_at : appliedType% RPH.ModelHeight.Metric.maximum_at := @(application% RPH.ModelHeight.Metric.maximum_at)

theorem RPH.Recheck.ModelHeight.Metric.normalized_height : appliedType% RPH.ModelHeight.Metric.normalized_height := @(application% RPH.ModelHeight.Metric.normalized_height)

theorem RPH.Recheck.ModelHeight.Cover.exact_square_frame : appliedType% RPH.ModelHeight.Cover.exact_square_frame := @(application% RPH.ModelHeight.Cover.exact_square_frame)

theorem RPH.Recheck.ModelHeight.Cover.paired_of_exact : appliedType% RPH.ModelHeight.Cover.paired_of_exact := @(application% RPH.ModelHeight.Cover.paired_of_exact)

theorem RPH.Recheck.ModelHeight.Cover.exact_pair : appliedType% RPH.ModelHeight.Cover.exact_pair := @(application% RPH.ModelHeight.Cover.exact_pair)

theorem RPH.Recheck.ModelHeight.Pencil.initial_weights : appliedType% RPH.ModelHeight.Pencil.initial_weights := @(application% RPH.ModelHeight.Pencil.initial_weights)

theorem RPH.Recheck.ModelHeight.log_of_comparison : appliedType% RPH.ModelHeight.log_of_comparison := @(application% RPH.ModelHeight.log_of_comparison)

theorem RPH.Recheck.ModelHeight.pole_bound_of_comparison : appliedType% RPH.ModelHeight.pole_bound_of_comparison := @(application% RPH.ModelHeight.pole_bound_of_comparison)

theorem RPH.Recheck.ModelHeight.Cover.arithmetic_control : appliedType% RPH.ModelHeight.Cover.arithmetic_control := @(application% RPH.ModelHeight.Cover.arithmetic_control)

theorem RPH.Recheck.ModelHeight.Cover.finite_control : appliedType% RPH.ModelHeight.Cover.finite_control := @(application% RPH.ModelHeight.Cover.finite_control)

theorem RPH.Recheck.ModelHeight.Metric.lower_at : appliedType% RPH.ModelHeight.Metric.lower_at := @(application% RPH.ModelHeight.Metric.lower_at)

theorem RPH.Recheck.ModelHeight.integral_generators : appliedType% RPH.ModelHeight.integral_generators := @(application% RPH.ModelHeight.integral_generators)

theorem RPH.Recheck.ModelHeight.near_generator : appliedType% RPH.ModelHeight.near_generator := @(application% RPH.ModelHeight.near_generator)

theorem RPH.Recheck.ModelHeight.Cover.choose_frame : appliedType% RPH.ModelHeight.Cover.choose_frame := @(application% RPH.ModelHeight.Cover.choose_frame)

theorem RPH.Recheck.ModelHeight.Cover.frame_values : appliedType% RPH.ModelHeight.Cover.frame_values := @(application% RPH.ModelHeight.Cover.frame_values)

theorem RPH.Recheck.ModelHeight.Cover.family_model : appliedType% RPH.ModelHeight.Cover.family_model := @(application% RPH.ModelHeight.Cover.family_model)

theorem RPH.Recheck.ModelHeight.Cover.base_model : appliedType% RPH.ModelHeight.Cover.base_model := @(application% RPH.ModelHeight.Cover.base_model)

theorem RPH.Recheck.ModelHeight.Cover.big_model : appliedType% RPH.ModelHeight.Cover.big_model := @(application% RPH.ModelHeight.Cover.big_model)

theorem RPH.Recheck.ModelHeight.Metric.generated_height : appliedType% RPH.ModelHeight.Metric.generated_height := @(application% RPH.ModelHeight.Metric.generated_height)

theorem RPH.Recheck.ModelHeight.Metric.maximum_pos : appliedType% RPH.ModelHeight.Metric.maximum_pos := @(application% RPH.ModelHeight.Metric.maximum_pos)

theorem RPH.Recheck.ModelHeight.Metric.maximum_conj : appliedType% RPH.ModelHeight.Metric.maximum_conj := @(application% RPH.ModelHeight.Metric.maximum_conj)

theorem RPH.Recheck.ModelHeight.Metric.normalized_lower : appliedType% RPH.ModelHeight.Metric.normalized_lower := @(application% RPH.ModelHeight.Metric.normalized_lower)

theorem RPH.Recheck.ModelHeight.Cover.to_chart : appliedType% RPH.ModelHeight.Cover.to_chart := @(application% RPH.ModelHeight.Cover.to_chart)

theorem RPH.Recheck.ModelHeight.charts_of_sections : appliedType% RPH.ModelHeight.charts_of_sections := @(application% RPH.ModelHeight.charts_of_sections)

theorem RPH.Recheck.ModelHeight.pole_bound_of_sections : appliedType% RPH.ModelHeight.pole_bound_of_sections := @(application% RPH.ModelHeight.pole_bound_of_sections)

theorem RPH.Recheck.ModelHeight.Cover.log_sections : appliedType% RPH.ModelHeight.Cover.log_sections := @(application% RPH.ModelHeight.Cover.log_sections)

theorem RPH.Recheck.ModelHeight.Arithmetic.extension : appliedType% RPH.ModelHeight.Arithmetic.extension := @(application% RPH.ModelHeight.Arithmetic.extension)

theorem RPH.Recheck.ModelHeight.Cover.infinity_units : appliedType% RPH.ModelHeight.Cover.infinity_units := @(application% RPH.ModelHeight.Cover.infinity_units)

theorem RPH.Recheck.ModelHeight.Cover.RealizesJ.regular : appliedType% RPH.ModelHeight.Cover.RealizesJ.regular := @(application% RPH.ModelHeight.Cover.RealizesJ.regular)

theorem RPH.Recheck.ModelHeight.Metric.generator_ratio : appliedType% RPH.ModelHeight.Metric.generator_ratio := @(application% RPH.ModelHeight.Metric.generator_ratio)

theorem RPH.Recheck.ModelHeight.Metric.generator_norm : appliedType% RPH.ModelHeight.Metric.generator_norm := @(application% RPH.ModelHeight.Metric.generator_norm)

theorem RPH.Recheck.ModelHeight.Metric.generated_at : appliedType% RPH.ModelHeight.Metric.generated_at := @(application% RPH.ModelHeight.Metric.generated_at)

theorem RPH.Recheck.ModelHeight.Cover.control : appliedType% RPH.ModelHeight.Cover.control := @(application% RPH.ModelHeight.Cover.control)

theorem RPH.Recheck.ModelHeight.Cover.local_bound : appliedType% RPH.ModelHeight.Cover.local_bound := @(application% RPH.ModelHeight.Cover.local_bound)

theorem RPH.Recheck.ModelHeight.Cover.coefficients : appliedType% RPH.ModelHeight.Cover.coefficients := @(application% RPH.ModelHeight.Cover.coefficients)

theorem RPH.Recheck.ModelHeight.Cover.sections_of_log : appliedType% RPH.ModelHeight.Cover.sections_of_log := @(application% RPH.ModelHeight.Cover.sections_of_log)

theorem RPH.Recheck.ModelHeight.branch_sections_of_log : appliedType% RPH.ModelHeight.branch_sections_of_log := @(application% RPH.ModelHeight.branch_sections_of_log)

theorem RPH.Recheck.ModelHeight.pole_bound_of_log : appliedType% RPH.ModelHeight.pole_bound_of_log := @(application% RPH.ModelHeight.pole_bound_of_log)

theorem RPH.Recheck.ModelHeight.Cover.CorrectedChart.match_near : appliedType% RPH.ModelHeight.Cover.CorrectedChart.match_near := @(application% RPH.ModelHeight.Cover.CorrectedChart.match_near)

theorem RPH.Recheck.ModelHeight.Cover.matches_outside : appliedType% RPH.ModelHeight.Cover.matches_outside := @(application% RPH.ModelHeight.Cover.matches_outside)

theorem RPH.Recheck.ModelHeight.metrics : appliedType% RPH.ModelHeight.metrics := @(application% RPH.ModelHeight.metrics)

theorem RPH.Recheck.ModelHeight.exact_height : appliedType% RPH.ModelHeight.exact_height := @(application% RPH.ModelHeight.exact_height)

theorem RPH.Recheck.ModelHeight.spread : appliedType% RPH.ModelHeight.spread := @(application% RPH.ModelHeight.spread)

theorem RPH.Recheck.ModelHeight.choose_model : appliedType% RPH.ModelHeight.choose_model := @(application% RPH.ModelHeight.choose_model)

theorem RPH.Recheck.ModelHeight.bound : appliedType% RPH.ModelHeight.bound := @(application% RPH.ModelHeight.bound)

theorem RPH.Recheck.ModelHeight.Family.Over.product : appliedType% RPH.ModelHeight.Family.Over.product := @(application% RPH.ModelHeight.Family.Over.product)

theorem RPH.Recheck.ModelHeight.Family.Has.mul : appliedType% RPH.ModelHeight.Family.Has.mul := @(application% RPH.ModelHeight.Family.Has.mul)

theorem RPH.Recheck.ModelHeight.Family.powers : appliedType% RPH.ModelHeight.Family.powers := @(application% RPH.ModelHeight.Family.powers)

theorem RPH.Recheck.ModelHeight.Family.monomials : appliedType% RPH.ModelHeight.Family.monomials := @(application% RPH.ModelHeight.Family.monomials)

theorem RPH.Recheck.ModelHeight.Cover.normalized_family : appliedType% RPH.ModelHeight.Cover.normalized_family := @(application% RPH.ModelHeight.Cover.normalized_family)

theorem RPH.Recheck.ModelHeight.Cover.big_family : appliedType% RPH.ModelHeight.Cover.big_family := @(application% RPH.ModelHeight.Cover.big_family)

theorem RPH.Recheck.ModelHeight.Metric.finite_support : appliedType% RPH.ModelHeight.Metric.finite_support := @(application% RPH.ModelHeight.Metric.finite_support)

theorem RPH.Recheck.ModelHeight.Metric.local_equation : appliedType% RPH.ModelHeight.Metric.local_equation := @(application% RPH.ModelHeight.Metric.local_equation)

theorem RPH.Recheck.ModelHeight.Metric.equation_exists : appliedType% RPH.ModelHeight.Metric.equation_exists := @(application% RPH.ModelHeight.Metric.equation_exists)

theorem RPH.Recheck.ModelHeight.Metric.equation_log : appliedType% RPH.ModelHeight.Metric.equation_log := @(application% RPH.ModelHeight.Metric.equation_log)

theorem RPH.Recheck.ModelHeight.Metric.degree_height : appliedType% RPH.ModelHeight.Metric.degree_height := @(application% RPH.ModelHeight.Metric.degree_height)

theorem RPH.Recheck.ModelHeight.Cover.outside : appliedType% RPH.ModelHeight.Cover.outside := @(application% RPH.ModelHeight.Cover.outside)

theorem RPH.Recheck.ModelHeight.Cover.equation_near : appliedType% RPH.ModelHeight.Cover.equation_near := @(application% RPH.ModelHeight.Cover.equation_near)

theorem RPH.Recheck.ModelHeight.Cover.CorrectedChart.pair_value : appliedType% RPH.ModelHeight.Cover.CorrectedChart.pair_value := @(application% RPH.ModelHeight.Cover.CorrectedChart.pair_value)

theorem RPH.Recheck.ModelHeight.local_cost : appliedType% RPH.ModelHeight.local_cost := @(application% RPH.ModelHeight.local_cost)

theorem RPH.Recheck.ModelHeight.global_cost : appliedType% RPH.ModelHeight.global_cost := @(application% RPH.ModelHeight.global_cost)

theorem RPH.Recheck.ModelHeight.Cover.pole_chart_at : appliedType% RPH.ModelHeight.Cover.pole_chart_at := @(application% RPH.ModelHeight.Cover.pole_chart_at)

theorem RPH.Recheck.ModelHeight.Cover.pole_charts : appliedType% RPH.ModelHeight.Cover.pole_charts := @(application% RPH.ModelHeight.Cover.pole_charts)

theorem RPH.Recheck.ModelHeight.Cover.pole_equations : appliedType% RPH.ModelHeight.Cover.pole_equations := @(application% RPH.ModelHeight.Cover.pole_equations)

theorem RPH.Recheck.ModelHeight.Cover.corrected_chart_at : appliedType% RPH.ModelHeight.Cover.corrected_chart_at := @(application% RPH.ModelHeight.Cover.corrected_chart_at)

theorem RPH.Recheck.ModelHeight.Cover.corrected_charts : appliedType% RPH.ModelHeight.Cover.corrected_charts := @(application% RPH.ModelHeight.Cover.corrected_charts)

theorem RPH.Recheck.ModelHeight.Family.polynomial : appliedType% RPH.ModelHeight.Family.polynomial := @(application% RPH.ModelHeight.Family.polynomial)

theorem RPH.Recheck.ModelHeight.realizes.product : appliedType% RPH.ModelHeight.realizes.product := @(application% RPH.ModelHeight.realizes.product)

theorem RPH.Recheck.ModelHeight.finite_family : appliedType% RPH.ModelHeight.finite_family := @(application% RPH.ModelHeight.finite_family)

theorem RPH.Recheck.ModelHeight.Ratio.value : appliedType% RPH.ModelHeight.Ratio.value := @(application% RPH.ModelHeight.Ratio.value)

theorem RPH.Recheck.ModelHeight.Cover.scalar_factor : appliedType% RPH.ModelHeight.Cover.scalar_factor := @(application% RPH.ModelHeight.Cover.scalar_factor)

theorem RPH.Recheck.ModelHeight.Cover.RationalFrame.nonzero : appliedType% RPH.ModelHeight.Cover.RationalFrame.nonzero := @(application% RPH.ModelHeight.Cover.RationalFrame.nonzero)

theorem RPH.Recheck.ModelHeight.Cover.RationalFrame.ratio_germ : appliedType% RPH.ModelHeight.Cover.RationalFrame.ratio_germ := @(application% RPH.ModelHeight.Cover.RationalFrame.ratio_germ)

theorem RPH.Recheck.ModelHeight.Cover.reach : appliedType% RPH.ModelHeight.Cover.reach := @(application% RPH.ModelHeight.Cover.reach)

theorem RPH.Recheck.ModelHeight.resolve : appliedType% RPH.ModelHeight.resolve := @(application% RPH.ModelHeight.resolve)

theorem RPH.Recheck.ModelHeight.Family.Clears.product : appliedType% RPH.ModelHeight.Family.Clears.product := @(application% RPH.ModelHeight.Family.Clears.product)

theorem RPH.Recheck.ModelHeight.segre_family : appliedType% RPH.ModelHeight.segre_family := @(application% RPH.ModelHeight.segre_family)

theorem RPH.Recheck.ModelHeight.Cover.global_unit : appliedType% RPH.ModelHeight.Cover.global_unit := @(application% RPH.ModelHeight.Cover.global_unit)

theorem RPH.Recheck.ModelHeight.Cover.segre_unit : appliedType% RPH.ModelHeight.Cover.segre_unit := @(application% RPH.ModelHeight.Cover.segre_unit)

theorem RPH.Recheck.ModelHeight.Cover.selected : appliedType% RPH.ModelHeight.Cover.selected := @(application% RPH.ModelHeight.Cover.selected)

theorem RPH.Recheck.ModelHeight.smooth_model : appliedType% RPH.ModelHeight.smooth_model := @(application% RPH.ModelHeight.smooth_model)

theorem RPH.Recheck.ModelHeight.specialize : appliedType% RPH.ModelHeight.specialize := @(application% RPH.ModelHeight.specialize)

theorem RPH.Recheck.ModelHeight.Cover.global_ratio : appliedType% RPH.ModelHeight.Cover.global_ratio := @(application% RPH.ModelHeight.Cover.global_ratio)

theorem RPH.Recheck.ModelHeight.Cover.family_ratios : appliedType% RPH.ModelHeight.Cover.family_ratios := @(application% RPH.ModelHeight.Cover.family_ratios)

theorem RPH.Recheck.ModelHeight.Cover.point_bound : appliedType% RPH.ModelHeight.Cover.point_bound := @(application% RPH.ModelHeight.Cover.point_bound)

theorem RPH.Recheck.ModelHeight.Cover.uniform_bound : appliedType% RPH.ModelHeight.Cover.uniform_bound := @(application% RPH.ModelHeight.Cover.uniform_bound)

theorem RPH.Recheck.ModelHeight.Metric.integral_equation : appliedType% RPH.ModelHeight.Metric.integral_equation := @(application% RPH.ModelHeight.Metric.integral_equation)

theorem RPH.Recheck.ModelHeight.Metric.finite_section : appliedType% RPH.ModelHeight.Metric.finite_section := @(application% RPH.ModelHeight.Metric.finite_section)

theorem RPH.Recheck.ModelHeight.Metric.complex_section : appliedType% RPH.ModelHeight.Metric.complex_section := @(application% RPH.ModelHeight.Metric.complex_section)

theorem RPH.Recheck.ModelHeight.Metric.normalized_unit : appliedType% RPH.ModelHeight.Metric.normalized_unit := @(application% RPH.ModelHeight.Metric.normalized_unit)

theorem RPH.Recheck.Moving.fixed_bound : appliedType% RPH.Moving.fixed_bound := @(application% RPH.Moving.fixed_bound)

theorem RPH.Recheck.Moving.fixed_average : appliedType% RPH.Moving.fixed_average := @(application% RPH.Moving.fixed_average)

theorem RPH.Recheck.Moving.normalized_average : appliedType% RPH.Moving.normalized_average := @(application% RPH.Moving.normalized_average)

theorem RPH.Recheck.Moving.lower_of_expansions : appliedType% RPH.Moving.lower_of_expansions := @(application% RPH.Moving.lower_of_expansions)

theorem RPH.Recheck.Moving.moving_lower : appliedType% RPH.Moving.moving_lower := @(application% RPH.Moving.moving_lower)

theorem RPH.Recheck.Moving.moving_bases : appliedType% RPH.Moving.moving_bases := @(application% RPH.Moving.moving_bases)

theorem RPH.Recheck.Moving.moving_partial : appliedType% RPH.Moving.moving_partial := @(application% RPH.Moving.moving_partial)

theorem RPH.Recheck.Moving.moving_exchange : appliedType% RPH.Moving.moving_exchange := @(application% RPH.Moving.moving_exchange)

theorem RPH.Recheck.Moving.Total.moving_bases : appliedType% RPH.Moving.Total.moving_bases := @(application% RPH.Moving.Total.moving_bases)

theorem RPH.Recheck.Moving.Total.moving_partial : appliedType% RPH.Moving.Total.moving_partial := @(application% RPH.Moving.Total.moving_partial)

theorem RPH.Recheck.Moving.Total.moving_exchange : appliedType% RPH.Moving.Total.moving_exchange := @(application% RPH.Moving.Total.moving_exchange)

theorem RPH.Recheck.Moving.Total.fixedCost_lower : appliedType% RPH.Moving.Total.fixedCost_lower := @(application% RPH.Moving.Total.fixedCost_lower)

theorem RPH.Recheck.Moving.Total.fixedCost_limsup : appliedType% RPH.Moving.Total.fixedCost_limsup := @(application% RPH.Moving.Total.fixedCost_limsup)

theorem RPH.Recheck.Moving.Total.lower_of_ratio : appliedType% RPH.Moving.Total.lower_of_ratio := @(application% RPH.Moving.Total.lower_of_ratio)

theorem RPH.Recheck.Box.no_small_pole : appliedType% RPH.Box.no_small_pole := @(application% RPH.Box.no_small_pole)

theorem RPH.Recheck.Main.by_monodromy : appliedType% RPH.Main.by_monodromy := @(application% RPH.Main.by_monodromy)

theorem RPH.Recheck.Main.joint_by_monodromy : appliedType% RPH.Main.joint_by_monodromy := @(application% RPH.Main.joint_by_monodromy)

theorem RPH.Recheck.ParameterRational.no_samples : appliedType% RPH.ParameterRational.no_samples := @(application% RPH.ParameterRational.no_samples)

theorem RPH.Recheck.ParameterRational.irreducible_roots : appliedType% RPH.ParameterRational.irreducible_roots := @(application% RPH.ParameterRational.irreducible_roots)

theorem RPH.Recheck.ParameterRational.sample : appliedType% RPH.ParameterRational.sample := @(application% RPH.ParameterRational.sample)

theorem RPH.Recheck.ParameterRational.sample_field : appliedType% RPH.ParameterRational.sample_field := @(application% RPH.ParameterRational.sample_field)

theorem RPH.Recheck.ModelHeight.Cover.PoleOutside.outside : appliedType% RPH.ModelHeight.Cover.PoleOutside.outside := @(application% RPH.ModelHeight.Cover.PoleOutside.outside)

theorem RPH.Recheck.ModelHeight.Cover.outside_poles : appliedType% RPH.ModelHeight.Cover.outside_poles := @(application% RPH.ModelHeight.Cover.outside_poles)

theorem RPH.Recheck.ModelHeight.Pole.cartier : appliedType% RPH.ModelHeight.Pole.cartier := @(application% RPH.ModelHeight.Pole.cartier)

theorem RPH.Recheck.ModelHeight.Pole.model_near : appliedType% RPH.ModelHeight.Pole.model_near := @(application% RPH.ModelHeight.Pole.model_near)

theorem RPH.Recheck.ModelHeight.Cover.CorrectedChart.pole_steps : appliedType% RPH.ModelHeight.Cover.CorrectedChart.pole_steps := @(application% RPH.ModelHeight.Cover.CorrectedChart.pole_steps)

theorem RPH.Recheck.ModelHeight.Pole.Steps.logs : appliedType% RPH.ModelHeight.Pole.Steps.logs := @(application% RPH.ModelHeight.Pole.Steps.logs)

theorem RPH.Recheck.ModelHeight.Pole.good_model : appliedType% RPH.ModelHeight.Pole.good_model := @(application% RPH.ModelHeight.Pole.good_model)

theorem RPH.Recheck.ModelHeight.Pole.localHeight_eq : appliedType% RPH.ModelHeight.Pole.localHeight_eq := @(application% RPH.ModelHeight.Pole.localHeight_eq)

theorem RPH.Recheck.ModelHeight.Cover.matches_poles : appliedType% RPH.ModelHeight.Cover.matches_poles := @(application% RPH.ModelHeight.Cover.matches_poles)

theorem RPH.Recheck.LogCriteria.power_tuple : appliedType% RPH.LogCriteria.power_tuple := @(application% RPH.LogCriteria.power_tuple)

theorem RPH.Recheck.Coeff.Data.repeated_primes : appliedType% RPH.Coeff.Data.repeated_primes := @(application% RPH.Coeff.Data.repeated_primes)

theorem RPH.Recheck.Coeff.Data.simple_primes_on_good : appliedType% RPH.Coeff.Data.simple_primes_on_good := @(application% RPH.Coeff.Data.simple_primes_on_good)

theorem RPH.Recheck.Series.etale_at_positive : appliedType% RPH.Series.etale_at_positive := @(application% RPH.Series.etale_at_positive)

theorem RPH.Recheck.Series.index_gt_one : appliedType% RPH.Series.index_gt_one := @(application% RPH.Series.index_gt_one)

theorem RPH.Recheck.Series.etale_of_indices : appliedType% RPH.Series.etale_of_indices := @(application% RPH.Series.etale_of_indices)

theorem RPH.Recheck.Series.purity_of_branch : appliedType% RPH.Series.purity_of_branch := @(application% RPH.Series.purity_of_branch)

theorem RPH.Recheck.Series.ramified_order : appliedType% RPH.Series.ramified_order := @(application% RPH.Series.ramified_order)

theorem RPH.Recheck.Series.ramified_parameter : appliedType% RPH.Series.ramified_parameter := @(application% RPH.Series.ramified_parameter)

theorem RPH.Recheck.ChartCriteria.transition : appliedType% RPH.ChartCriteria.transition := @(application% RPH.ChartCriteria.transition)

theorem RPH.Recheck.Main.real_threshold : appliedType% RPH.Main.real_threshold := @(application% RPH.Main.real_threshold)

theorem RPH.Recheck.Series.no_samples : appliedType% RPH.Series.no_samples := @(application% RPH.Series.no_samples)

theorem RPH.Recheck.Series.irreducible_roots : appliedType% RPH.Series.irreducible_roots := @(application% RPH.Series.irreducible_roots)

theorem RPH.Recheck.Series.power_roots : appliedType% RPH.Series.power_roots := @(application% RPH.Series.power_roots)

theorem RPH.Recheck.LocalFrame.uniform_of_covers : appliedType% RPH.LocalFrame.uniform_of_covers := @(application% RPH.LocalFrame.uniform_of_covers)

theorem RPH.Recheck.Frame.uniform_of_covers : appliedType% RPH.Frame.uniform_of_covers := @(application% RPH.Frame.uniform_of_covers)

theorem RPH.Recheck.Frame.tuple_of_covers : appliedType% RPH.Frame.tuple_of_covers := @(application% RPH.Frame.tuple_of_covers)

theorem RPH.Recheck.Frame.threshold_of_covers : appliedType% RPH.Frame.threshold_of_covers := @(application% RPH.Frame.threshold_of_covers)

theorem RPH.Recheck.Frame.full_of_covers : appliedType% RPH.Frame.full_of_covers := @(application% RPH.Frame.full_of_covers)

theorem RPH.Recheck.Groups.quintics_of_covers : appliedType% RPH.Groups.quintics_of_covers := @(application% RPH.Groups.quintics_of_covers)

theorem RPH.Recheck.Series.captures : appliedType% RPH.Series.captures := @(application% RPH.Series.captures)

theorem RPH.Recheck.Series.sample_field : appliedType% RPH.Series.sample_field := @(application% RPH.Series.sample_field)

theorem RPH.Recheck.Main.by_exact_bounds : appliedType% RPH.Main.by_exact_bounds := @(application% RPH.Main.by_exact_bounds)

theorem RPH.Recheck.SimplePrime.twin_count : appliedType% RPH.SimplePrime.twin_count := @(application% RPH.SimplePrime.twin_count)

theorem RPH.Recheck.SimplePrime.twin_specialize : appliedType% RPH.SimplePrime.twin_specialize := @(application% RPH.SimplePrime.twin_specialize)

theorem RPH.Recheck.SimplePrime.prime_bound : appliedType% RPH.SimplePrime.prime_bound := @(application% RPH.SimplePrime.prime_bound)

theorem RPH.Recheck.SimplePrime.subboundary_snc : appliedType% RPH.SimplePrime.subboundary_snc := @(application% RPH.SimplePrime.subboundary_snc)

theorem RPH.Recheck.SimplePrime.twin_conclusion : appliedType% RPH.SimplePrime.twin_conclusion := @(application% RPH.SimplePrime.twin_conclusion)

theorem RPH.Recheck.SimplePrime.count_inequality : appliedType% RPH.SimplePrime.count_inequality := @(application% RPH.SimplePrime.count_inequality)

theorem RPH.Recheck.SimplePrime.radical_bound : appliedType% RPH.SimplePrime.radical_bound := @(application% RPH.SimplePrime.radical_bound)

theorem RPH.Recheck.SimplePrime.extra_over_base : appliedType% RPH.SimplePrime.extra_over_base := @(application% RPH.SimplePrime.extra_over_base)

theorem RPH.Recheck.SimplePrime.twin_equations : appliedType% RPH.SimplePrime.twin_equations := @(application% RPH.SimplePrime.twin_equations)

theorem RPH.Recheck.SimplePrime.moving_away : appliedType% RPH.SimplePrime.moving_away := @(application% RPH.SimplePrime.moving_away)

theorem RPH.Recheck.SimplePrime.moving_full : appliedType% RPH.SimplePrime.moving_full := @(application% RPH.SimplePrime.moving_full)

theorem RPH.Recheck.SimplePrime.fixed_full : appliedType% RPH.SimplePrime.fixed_full := @(application% RPH.SimplePrime.fixed_full)

theorem RPH.Recheck.SimplePrime.Gap.finite_threshold : appliedType% RPH.SimplePrime.Gap.finite_threshold := @(application% RPH.SimplePrime.Gap.finite_threshold)

theorem RPH.Recheck.SimplePrime.Gap.finite_exists : appliedType% RPH.SimplePrime.Gap.finite_exists := @(application% RPH.SimplePrime.Gap.finite_exists)

theorem RPH.Recheck.SimplePrime.Gap.below : appliedType% RPH.SimplePrime.Gap.below := @(application% RPH.SimplePrime.Gap.below)

theorem RPH.Recheck.SimplePrime.gap_infinite : appliedType% RPH.SimplePrime.gap_infinite := @(application% RPH.SimplePrime.gap_infinite)

theorem RPH.Recheck.SimplePrime.gap_three_halves : appliedType% RPH.SimplePrime.gap_three_halves := @(application% RPH.SimplePrime.gap_three_halves)

theorem RPH.Recheck.SimplePrime.Gap.power_frame : appliedType% RPH.SimplePrime.Gap.power_frame := @(application% RPH.SimplePrime.Gap.power_frame)

theorem RPH.Recheck.SimplePrime.Gap.powers : appliedType% RPH.SimplePrime.Gap.powers := @(application% RPH.SimplePrime.Gap.powers)

theorem RPH.Recheck.SimplePrime.Gap.slice_total : appliedType% RPH.SimplePrime.Gap.slice_total := @(application% RPH.SimplePrime.Gap.slice_total)

theorem RPH.Recheck.SimplePrime.full_geometric : appliedType% RPH.SimplePrime.full_geometric := @(application% RPH.SimplePrime.full_geometric)

theorem RPH.Recheck.SimplePrime.moving_box : appliedType% RPH.SimplePrime.moving_box := @(application% RPH.SimplePrime.moving_box)

theorem RPH.Recheck.SimplePrime.local_growth_aux : appliedType% RPH.SimplePrime.local_growth_aux := @(application% RPH.SimplePrime.local_growth_aux)

theorem RPH.Recheck.SimplePrime.CorrectedTwin.match_near : appliedType% RPH.SimplePrime.CorrectedTwin.match_near := @(application% RPH.SimplePrime.CorrectedTwin.match_near)

theorem RPH.Recheck.SimplePrime.matches_twin : appliedType% RPH.SimplePrime.matches_twin := @(application% RPH.SimplePrime.matches_twin)

theorem RPH.Recheck.SimplePrime.twin_model : appliedType% RPH.SimplePrime.twin_model := @(application% RPH.SimplePrime.twin_model)

theorem RPH.Recheck.SimplePrime.outside_twin : appliedType% RPH.SimplePrime.outside_twin := @(application% RPH.SimplePrime.outside_twin)

theorem RPH.Recheck.SimplePrime.CorrectedTwin.pair_value : appliedType% RPH.SimplePrime.CorrectedTwin.pair_value := @(application% RPH.SimplePrime.CorrectedTwin.pair_value)

theorem RPH.Recheck.SimplePrime.CorrectedTwin.factor_new : appliedType% RPH.SimplePrime.CorrectedTwin.factor_new := @(application% RPH.SimplePrime.CorrectedTwin.factor_new)

-- Keep both local-ring and domain assumptions of the source.
set_option linter.overlappingInstances false in
theorem RPH.Recheck.SimplePrime.crossing_sub : appliedType% RPH.SimplePrime.crossing_sub := @(application% RPH.SimplePrime.crossing_sub)

theorem RPH.Recheck.ModelHeight.OverBase.JacobianDecomposition.horizontal_simple : appliedType% RPH.ModelHeight.OverBase.JacobianDecomposition.horizontal_simple := @(application% RPH.ModelHeight.OverBase.JacobianDecomposition.horizontal_simple)

theorem RPH.Recheck.SimplePrime.corrected_twin_at : appliedType% RPH.SimplePrime.corrected_twin_at := @(application% RPH.SimplePrime.corrected_twin_at)

theorem RPH.Recheck.SimplePrime.twin_sections : appliedType% RPH.SimplePrime.twin_sections := @(application% RPH.SimplePrime.twin_sections)

theorem RPH.Recheck.SimplePrime.full_space : appliedType% RPH.SimplePrime.full_space := @(application% RPH.SimplePrime.full_space)

theorem RPH.Recheck.SimplePrime.twin_at : appliedType% RPH.SimplePrime.twin_at := @(application% RPH.SimplePrime.twin_at)

theorem RPH.Recheck.SimplePrime.twin_charts : appliedType% RPH.SimplePrime.twin_charts := @(application% RPH.SimplePrime.twin_charts)

theorem RPH.Recheck.SimplePrime.pole_in_boundary : appliedType% RPH.SimplePrime.pole_in_boundary := @(application% RPH.SimplePrime.pole_in_boundary)

theorem RPH.Recheck.SimplePrime.twin_local_cost : appliedType% RPH.SimplePrime.twin_local_cost := @(application% RPH.SimplePrime.twin_local_cost)

theorem RPH.Recheck.Sparse.reduction : appliedType% RPH.Sparse.reduction := @(application% RPH.Sparse.reduction)

theorem RPH.Recheck.Main.sparse_threshold : appliedType% RPH.Main.sparse_threshold := @(application% RPH.Main.sparse_threshold)

theorem RPH.Recheck.Splitting.closure_trivial : appliedType% RPH.Splitting.closure_trivial := @(application% RPH.Splitting.closure_trivial)

theorem RPH.Recheck.Splitting.all_equations : appliedType% RPH.Splitting.all_equations := @(application% RPH.Splitting.all_equations)

theorem RPH.Recheck.Splitting.splits_at_power : appliedType% RPH.Splitting.splits_at_power := @(application% RPH.Splitting.splits_at_power)

theorem RPH.Recheck.Splitting.etale_splits : appliedType% RPH.Splitting.etale_splits := @(application% RPH.Splitting.etale_splits)

theorem RPH.Recheck.Splitting.comparison_trivial : appliedType% RPH.Splitting.comparison_trivial := @(application% RPH.Splitting.comparison_trivial)

theorem RPH.Recheck.Splitting.complex_trivial : appliedType% RPH.Splitting.complex_trivial := @(application% RPH.Splitting.complex_trivial)

theorem RPH.Recheck.Splitting.geometric_trivial : appliedType% RPH.Splitting.geometric_trivial := @(application% RPH.Splitting.geometric_trivial)

theorem RPH.Recheck.Splitting.generic_trivial : appliedType% RPH.Splitting.generic_trivial := @(application% RPH.Splitting.generic_trivial)

theorem RPH.Recheck.VojtaUse.inequality : appliedType% RPH.VojtaUse.inequality := @(application% RPH.VojtaUse.inequality)

theorem RPH.Recheck.VojtaUse.denominator : appliedType% RPH.VojtaUse.denominator := @(application% RPH.VojtaUse.denominator)
