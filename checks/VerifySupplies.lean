module

public import RPHInputs
import all OAI.NumberTheory.Transcendence.Geo.Smooth.PD
import all Pcf.Stacks.Purity.Tag0BMA
import all RPHInputs.CClassification
import all RPHInputs.CComparison
import all RPHInputs.CFibres
import all RPHInputs.CGeometry
import all RPHInputs.CInterface
import all StableAdams.Geometry.ComplexAnalytic.RiemannExistence.FullyFaithful.FiniteEtaleCoveringMap
import all StableAdams.Geometry.ComplexAnalytic.RiemannExistence.FullyFaithful.IsoOfHomeomorph
import all StableAdams.Geometry.RealAlgebraic.LocalContractibility.ComplexPoints
import all TauCetiRPH.Monodromy

@[expose] public section

set_option pp.fullNames true
set_option pp.fieldNotation false
set_option maxHeartbeats 4000000

#check @Pcf.Stacks.zariskiNagataPurity
#print Pcf.Stacks.zariskiNagataPurity
#print axioms Pcf.Stacks.zariskiNagataPurity

#check @IsRegularLocalRing.uniqueFactorizationMonoid
#print IsRegularLocalRing.uniqueFactorizationMonoid
#print axioms IsRegularLocalRing.uniqueFactorizationMonoid

#check @StableAdams.EtaleHomotopyType.Artin.finite_etale_isCoveringMap
#print StableAdams.EtaleHomotopyType.Artin.finite_etale_isCoveringMap
#print axioms StableAdams.EtaleHomotopyType.Artin.finite_etale_isCoveringMap

#check @StableAdams.EtaleHomotopyType.Artin.existsUnique_iso_of_homeomorph
#print StableAdams.EtaleHomotopyType.Artin.existsUnique_iso_of_homeomorph
#print axioms StableAdams.EtaleHomotopyType.Artin.existsUnique_iso_of_homeomorph

#check @StableAdams.ConnectiveComplexKTheory.SingularLocal.slc_AffPt
#print StableAdams.ConnectiveComplexKTheory.SingularLocal.slc_AffPt
#print axioms StableAdams.ConnectiveComplexKTheory.SingularLocal.slc_AffPt

#check @IsCoveringMap.exists_map_of_monodromyNatTrans
#print IsCoveringMap.exists_map_of_monodromyNatTrans
#print axioms IsCoveringMap.exists_map_of_monodromyNatTrans

#check @RPH.Splitting.Complex.sheets
#print RPH.Splitting.Complex.sheets
#print axioms RPH.Splitting.Complex.sheets

#check @RPH.Splitting.Complex.constantMatches
#print RPH.Splitting.Complex.constantMatches
#print axioms RPH.Splitting.Complex.constantMatches

#check @RPH.Splitting.Complex.pullMatches
#print RPH.Splitting.Complex.pullMatches
#print axioms RPH.Splitting.Complex.pullMatches

#check @RPH.Splitting.Complex.matchesIso
#print RPH.Splitting.Complex.matchesIso
#print axioms RPH.Splitting.Complex.matchesIso

#check @RPH.Splitting.Complex.homeoOfIso
#print RPH.Splitting.Complex.homeoOfIso
#print axioms RPH.Splitting.Complex.homeoOfIso

#check @RPH.Splitting.Complex.chartHomeo
#print RPH.Splitting.Complex.chartHomeo
#print axioms RPH.Splitting.Complex.chartHomeo

#check @RPH.Splitting.Complex.data
#print RPH.Splitting.Complex.data
#print axioms RPH.Splitting.Complex.data

#check @RPH.Splitting.Complex.piSections
#print RPH.Splitting.Complex.piSections
#print axioms RPH.Splitting.Complex.piSections

#check @RPH.Splitting.Complex.pullFibres
#print RPH.Splitting.Complex.pullFibres
#print axioms RPH.Splitting.Complex.pullFibres

#check @RPH.Splitting.Complex.localPath
#print RPH.Splitting.Complex.localPath
#print axioms RPH.Splitting.Complex.localPath

#check @RPH.Splitting.Complex.covering
#print RPH.Splitting.Complex.covering
#print axioms RPH.Splitting.Complex.covering

#check @RPH.Splitting.Complex.reflectIso
#print RPH.Splitting.Complex.reflectIso
#print axioms RPH.Splitting.Complex.reflectIso

#check @RPH.Splitting.Complex.Points
#print RPH.Splitting.Complex.Points
#print axioms RPH.Splitting.Complex.Points

#check @RPH.Splitting.Complex.pointsTopology
#print RPH.Splitting.Complex.pointsTopology
#print axioms RPH.Splitting.Complex.pointsTopology

#check @RPH.Splitting.Complex.proj
#print RPH.Splitting.Complex.proj
#print axioms RPH.Splitting.Complex.proj

/- Instantiate the setup in the constructions themselves. -/

noncomputable def RPH.Recheck.ModelHeight.Family.inverse : appliedType% RPH.ModelHeight.Family.inverse :=
  @(application% RPH.ModelHeight.Family.inverse)

#check @RPH.Recheck.ModelHeight.Family.inverse
#print RPH.Recheck.ModelHeight.Family.inverse
#print axioms RPH.Recheck.ModelHeight.Family.inverse

noncomputable def RPH.Recheck.ModelHeight.Pencil.single : appliedType% RPH.ModelHeight.Pencil.single :=
  @(application% RPH.ModelHeight.Pencil.single)

#check @RPH.Recheck.ModelHeight.Pencil.single
#print RPH.Recheck.ModelHeight.Pencil.single
#print axioms RPH.Recheck.ModelHeight.Pencil.single

noncomputable def RPH.Recheck.ModelHeight.Pencil.initial : appliedType% RPH.ModelHeight.Pencil.initial :=
  @(application% RPH.ModelHeight.Pencil.initial)

#check @RPH.Recheck.ModelHeight.Pencil.initial
#print RPH.Recheck.ModelHeight.Pencil.initial
#print axioms RPH.Recheck.ModelHeight.Pencil.initial

noncomputable def RPH.Recheck.ModelHeight.Metric.supMetric : appliedType% RPH.ModelHeight.Metric.supMetric :=
  @(application% RPH.ModelHeight.Metric.supMetric)

#check @RPH.Recheck.ModelHeight.Metric.supMetric
#print RPH.Recheck.ModelHeight.Metric.supMetric
#print axioms RPH.Recheck.ModelHeight.Metric.supMetric

noncomputable def RPH.Recheck.ModelHeight.Metric.normalized : appliedType% RPH.ModelHeight.Metric.normalized :=
  @(application% RPH.ModelHeight.Metric.normalized)

#check @RPH.Recheck.ModelHeight.Metric.normalized
#print RPH.Recheck.ModelHeight.Metric.normalized
#print axioms RPH.Recheck.ModelHeight.Metric.normalized

noncomputable def RPH.Recheck.ModelHeight.Family.product : appliedType% RPH.ModelHeight.Family.product :=
  @(application% RPH.ModelHeight.Family.product)

#check @RPH.Recheck.ModelHeight.Family.product
#print RPH.Recheck.ModelHeight.Family.product
#print axioms RPH.Recheck.ModelHeight.Family.product

noncomputable def RPH.Recheck.ModelHeight.Cover.PoleOutside : appliedType% RPH.ModelHeight.Cover.PoleOutside :=
  @(application% RPH.ModelHeight.Cover.PoleOutside)

#check @RPH.Recheck.ModelHeight.Cover.PoleOutside
#print RPH.Recheck.ModelHeight.Cover.PoleOutside
#print axioms RPH.Recheck.ModelHeight.Cover.PoleOutside

noncomputable def RPH.Recheck.ModelHeight.Pole.localHeight : appliedType% RPH.ModelHeight.Pole.localHeight :=
  @(application% RPH.ModelHeight.Pole.localHeight)

#check @RPH.Recheck.ModelHeight.Pole.localHeight
#print RPH.Recheck.ModelHeight.Pole.localHeight
#print axioms RPH.Recheck.ModelHeight.Pole.localHeight
