module

public import RPH.Classification
public import Mathlib.Order.Filter.FilterProduct
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.RingTheory.Trace.Basic

@[expose] public section


/-! Thin descent on integer inputs. A hypothetical nonthin image defines
an ultrafilter avoiding all rational thin sets. Its rational germs algebraic
over the generic point must be rational functions. Trace-dual coordinates
give the same conclusion after extension of the constants. -/
noncomputable section
open scoped Classical
open Filter Polynomial
namespace RPH.Descent
variable {k : ℕ} {K : Type} [Field K]

abbrev Point (k : ℕ) := Fin k → ℤ
abbrev Space (u : Ultrafilter (Point k)) := Germ (u : Filter (Point k)) ℂ

def avoids (u : Ultrafilter (Point k)) : Prop :=
  ∀ T : Set (Point k), PolyThin ℚ T → ∀ᶠ z in (u : Filter (Point k)), z ∉ T

theorem witness {T : Set (Point k)} (ht : ¬PolyThin ℚ T) :
    ∃ u : Ultrafilter (Point k), avoids u ∧ ∀ᶠ z in (u : Filter (Point k)), z ∈ T := by
  have hemp : PolyThin ℚ (∅ : Set (Point k)) :=
    .subset (.closed 1 one_ne_zero) (Set.empty_subset _)
  let U : Filter (Point k) := {
    sets := {s | PolyThin ℚ (T \ s)}
    univ_sets := by change PolyThin ℚ (T \ Set.univ); simpa using hemp
    sets_of_superset := fun hs h => PolyThin.subset hs (Set.sdiff_subset_sdiff_right h)
    inter_sets := fun hs ht => PolyThin.subset (PolyThin.union hs ht)
      (by rw [Set.sdiff_inter]) }
  have : U.NeBot := by
    rw [neBot_iff, ne_eq, ← empty_mem_iff_bot]
    change ¬PolyThin ℚ (T \ ∅)
    simpa using ht
  refine ⟨Ultrafilter.of U, fun s hs => Ultrafilter.of_le U ?_,Ultrafilter.of_le U ?_⟩
  · change PolyThin ℚ (T \ {z | z ∉ s})
    exact .subset hs (by intro x h; exact not_not.mp h.2)
  · change PolyThin ℚ (T \ T)
    simpa using hemp

variable (u : Ultrafilter (Point k))
def constC : ℂ →+* Space u :=
  (Germ.coeRingHom _).comp (Pi.constRingHom _ ℂ)

instance spaceCharZero : CharZero (Space u) :=
  ⟨fun a b h => Nat.cast_injective (R := ℂ) ((constC u).injective (by simpa using h))⟩

def vars (i : Fin k) : Space u := Germ.ofFun (fun z : Point k => (z i : ℂ))

def points (σ : K →+* ℂ) : Params k K →+* (Point k → ℂ) :=
  RingHom.pi fun z => σ.comp (MvPolynomial.eval (fun i => (z i : K)))

def embed (σ : K →+* ℂ) : Params k K →+* Space u :=
  (Germ.coeRingHom _).comp (points σ)

theorem embed_eq (σ : K →+* ℂ) :
    embed u σ = MvPolynomial.eval₂Hom ((constC u).comp σ) (vars u) := by
  apply MvPolynomial.ringHom_ext
  · intro x
    rw [MvPolynomial.eval₂Hom_C]
    change Germ.ofFun (points σ (MvPolynomial.C x)) = Germ.ofFun (fun _ : Point k => σ x)
    apply congrArg Germ.ofFun
    funext z
    simp [points]
  · intro i
    rw [MvPolynomial.eval₂Hom_X']
    change Germ.ofFun (points σ (MvPolynomial.X i)) = Germ.ofFun (fun z : Point k => (z i : ℂ))
    apply congrArg Germ.ofFun
    funext z
    simp [points]

theorem specialization (σ : K →+* ℂ) (F : Family k K) (y : Point k → K) :
    eval₂ (embed u σ) (Germ.ofFun (σ ∘ y)) F = 0 ↔
    ∀ᶠ z in (u : Filter (Point k)), (specialize F z).IsRoot (y z) := by
  change eval₂ ((Germ.coeRingHom _).comp (points σ)) ((Germ.coeRingHom _) (σ ∘ y)) F = 0 ↔ _
  rw [← hom_eval₂]
  change Germ.ofFun (eval₂ (points σ) (σ ∘ y) F) =
    Germ.ofFun (fun _ : Point k => (0 : ℂ)) ↔ _
  rw [Germ.coe_eq]
  apply eventually_congr
  filter_upwards with z
  change (Pi.evalRingHom _ z) (eval₂ (points σ) (σ ∘ y) F) = 0 ↔ _
  rw [hom_eval₂]
  change eval₂ (σ.comp (MvPolynomial.eval (fun i => (z i : K)))) (σ (y z)) F = 0 ↔ _
  rw [← hom_eval₂, map_eq_zero_iff σ σ.injective]
  simp [specialize,IsRoot,eval_map]

theorem indep (hu : avoids u) : AlgebraicIndependent ℚ (vars u) := by
  rw [algebraicIndependent_iff_injective_aeval]
  apply (injective_iff_map_eq_zero _).mpr
  intro A ha
  by_contra h
  have he : embed u (algebraMap ℚ ℂ) A = 0 := by
    rw [embed_eq]
    rw [MvPolynomial.aeval_eq_eval₂Hom] at ha
    have hcomp : (constC u).comp (algebraMap ℚ ℂ) = algebraMap ℚ (Space u) :=
      Subsingleton.elim _ _
    rwa [hcomp]
  change Germ.ofFun (points (algebraMap ℚ ℂ) A) = Germ.ofFun (fun _ : Point k => (0:ℂ)) at he
  obtain ⟨z,hz,he'⟩ := ((hu _ (.closed A h)).and (Germ.coe_eq.mp he)).exists
  exact hz ((map_eq_zero_iff (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective).mp he')


theorem injective [NumberField K] (hu : avoids u) (σ : K →+* ℂ) :
    Function.Injective (embed u σ) := by
  let : Algebra K (Space u) := ((constC u).comp σ).toAlgebra
  have := IsScalarTower.of_algebraMap_eq (R := ℚ) (S := K) (A := Space u) fun q =>
    DFunLike.congr_fun (Subsingleton.elim (algebraMap ℚ (Space u))
      ((algebraMap K (Space u)).comp (algebraMap ℚ K))) q
  have hi := algebraicIndependent_iff_injective_aeval.mp ((indep u hu).extendScalars K)
  rw [embed_eq]
  exact hi

abbrev rat : ℚ →+* ℂ := algebraMap ℚ ℂ

theorem denominator {P : Polynomial (Functions k K)} (hp : Irreducible P)
    (hd : 2 ≤ P.natDegree) :
    let F := IsLocalization.integerNormalization (nonZeroDivisors (Params k K)) P
    Irreducible (generic F) ∧ 2 ≤ F.natDegree := by
  let F := IsLocalization.integerNormalization (nonZeroDivisors (Params k K)) P
  obtain ⟨b,hb,he⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors (Params k K)) P
  have hb' : algebraMap (Params k K) (Functions k K) b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (nonZeroDivisors.ne_zero hb)
  change generic F = _ at he
  have he' : generic F = C (algebraMap _ _ b) * P := by
    rw [he, ← smul_eq_C_mul, algebraMap_smul]
  change Irreducible (generic F) ∧ 2 ≤ F.natDegree
  rw [← generic_degree F, he', natDegree_C_mul hb']
  exact ⟨irreducible_mul_iff.mpr (.inr ⟨hp, isUnit_C.mpr (isUnit_iff_ne_zero.mpr hb')⟩),hd⟩

theorem rational_germ [Algebra (Functions k ℚ) (Space u)] (hu : avoids u)
    (hφ : (algebraMap (Functions k ℚ) (Space u)).comp (algebraMap (Params k ℚ) (Functions k ℚ)) =
      embed u rat)
    (y : Point k → ℚ) (hy : IsAlgebraic (Functions k ℚ) (Germ.ofFun (rat ∘ y) : Space u)) :
    ∃ r : Functions k ℚ, algebraMap _ (Space u) r = Germ.ofFun (rat ∘ y) := by
  let x : Space u := Germ.ofFun (rat ∘ y)
  let P := minpoly (Functions k ℚ) x
  have hi := isAlgebraic_iff_isIntegral.mp hy
  have hp : Irreducible P := minpoly.irreducible hi
  change x ∈ (algebraMap (Functions k ℚ) (Space u)).range
  rw [← minpoly.natDegree_eq_one_iff]
  change P.natDegree = 1
  have hh : 0 < P.natDegree := minpoly.natDegree_pos hi
  by_contra h
  have hd : 2 ≤ P.natDegree := by omega
  let F := IsLocalization.integerNormalization (nonZeroDivisors (Params k ℚ)) P
  obtain ⟨hF,dF⟩ := denominator hp hd
  have hxy : eval₂ (algebraMap (Functions k ℚ) (Space u)) x P = 0 := minpoly.aeval _ _
  have he := IsLocalization.integerNormalization_eval₂_eq_zero
    (nonZeroDivisors (Params k ℚ)) _ _ hxy
  rw [hφ] at he
  obtain ⟨z,hz,hz'⟩ := ((hu _ (.cover F hF dF)).and ((specialization u rat F y).mp he)).exists
  exact hz ⟨y z,hz'⟩


variable [NumberField K]

theorem constant_algebraic [Algebra (Functions k ℚ) (Space u)]
    (σ : K →+* ℂ) (b : K) : IsAlgebraic (Functions k ℚ) (constC u (σ b)) := by
  have := IsScalarTower.of_algebraMap_eq (R := ℚ) (S := Functions k ℚ) (A := Space u) fun q =>
    DFunLike.congr_fun (Subsingleton.elim (algebraMap ℚ (Space u))
      ((algebraMap (Functions k ℚ) (Space u)).comp (algebraMap ℚ _))) q
  let j : K →ₐ[ℚ] Space u := {
    toRingHom := (constC u).comp σ
    commutes' := fun q =>
      DFunLike.congr_fun (Subsingleton.elim (((constC u).comp σ).comp (algebraMap ℚ K))
        (algebraMap ℚ (Space u))) q }
  exact ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) b).algHom j).tower_top _

theorem root_algebraic [Algebra (Functions k ℚ) (Space u)] (hu : avoids u)
    (hφ : (algebraMap (Functions k ℚ) (Space u)).comp (algebraMap (Params k ℚ) (Functions k ℚ)) =
      embed u rat)
    (σ : K →+* ℂ) {F : Family k K} (hn : F ≠ 0) {y : Point k → K}
    (hy : ∀ᶠ z in (u : Filter (Point k)), (specialize F z).IsRoot (y z)) :
    IsAlgebraic (Functions k ℚ) (Germ.ofFun (σ ∘ y) : Space u) := by
  let A := algebraicClosure (Functions k ℚ) (Space u)
  have hx (i : Fin k) : vars u i ∈ A := by
    have hxi := DFunLike.congr_fun hφ (MvPolynomial.X i)
    rw [embed_eq, MvPolynomial.eval₂Hom_X'] at hxi
    rw [← hxi]
    exact A.algebraMap_mem _
  have hcoeff (p : Params k K) : embed u σ p ∈ A := by
    induction p using MvPolynomial.induction_on with
    | C b =>
      rw [embed_eq, MvPolynomial.eval₂Hom_C]
      exact mem_algebraicClosure_iff.mpr (constant_algebraic u σ b)
    | add p q hp hq => rw [map_add]; exact A.add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul]
      exact A.mul_mem hp (by rw [embed_eq, MvPolynomial.eval₂Hom_X']; exact hx i)
  let j : Params k K →+* A := (embed u σ).codRestrict A hcoeff
  have hi : Function.Injective j := fun _ _ e => injective u hu σ (congrArg Subtype.val e)
  have he : eval₂ (embed u σ) (Germ.ofFun (σ ∘ y)) F = 0 :=
    (specialization u σ F y).mpr hy
  have h : IsAlgebraic A (Germ.ofFun (σ ∘ y) : Space u) := by
    refine ⟨F.map j, fun he => hn (Polynomial.map_injective j hi (he.trans (Polynomial.map_zero j).symm)),?_⟩
    rw [aeval_def,eval₂_map]
    exact he
  exact h.restrictScalars (Functions k ℚ)

theorem trace_germ [Algebra (Functions k ℚ) (Space u)] (hu : avoids u)
    (hφ : (algebraMap (Functions k ℚ) (Space u)).comp (algebraMap (Params k ℚ) (Functions k ℚ)) =
      embed u rat)
    {F : Family k K} (hn : F ≠ 0) {y : Point k → K}
    (hy : ∀ᶠ z in (u : Filter (Point k)), (specialize F z).IsRoot (y z)) (b : K) :
    ∃ r : Functions k ℚ, algebraMap _ (Space u) r =
      Germ.ofFun (fun z => rat (Algebra.trace ℚ K (y z * b))) := by
  let t := fun z => Algebra.trace ℚ K (y z * b)
  apply rational_germ u hu hφ t
  have he : Germ.ofFun (rat ∘ t) =
      ∑ σ : K →ₐ[ℚ] ℂ, (Germ.ofFun (σ ∘ y) : Space u) * constC u (σ b) := by
    have he' : rat ∘ t = ∑ σ : K →ₐ[ℚ] ℂ, (σ ∘ y) * (fun _ => σ b) := by
      funext z
      simp [Function.comp_apply, t, rat, trace_eq_sum_embeddings ℂ,Finset.sum_apply]
    rw [he']
    exact map_sum (Germ.coeRingHom _) _ _
  rw [he, ← mem_algebraicClosure_iff]
  apply IntermediateField.sum_mem
  intro σ _
  apply IntermediateField.mul_mem
  · exact mem_algebraicClosure_iff.mpr (root_algebraic u hu hφ σ.toRingHom hn hy)
  exact mem_algebraicClosure_iff.mpr (constant_algebraic u σ.toRingHom b)


theorem extend_from_rat (σ : K →+* ℂ) (j : Functions k K →+* Space u)
    (hj : ∀ A : Params k K, j (algebraMap _ _ A) = embed u σ A)
    (φ : Functions k ℚ →+* Space u)
    (hφ : φ.comp (algebraMap (Params k ℚ) _) = embed u rat) (r : Functions k ℚ) :
    ∃ s : Functions k K, j s = φ r := by
  let f : Params k ℚ →+* Params k K := MvPolynomial.map (algebraMap ℚ K)
  have he : (embed u σ).comp f = embed u rat := by
    apply MvPolynomial.ringHom_ext
    · intro x
      simp [f,embed_eq]
    · intro i; simp [f,embed_eq]
  have h (A : Params k ℚ) : j (algebraMap _ _ (f A)) = φ (algebraMap _ _ A) :=
    (hj _).trans (DFunLike.congr_fun (he.trans hφ.symm) A)
  obtain ⟨A,B,_,rfl⟩ := IsFractionRing.div_surjective (Params k ℚ) r
  exact ⟨algebraMap _ _ (f A) / algebraMap _ _ (f B), by rw [map_div₀,map_div₀,h,h]⟩

set_option maxHeartbeats 650000 in
theorem root_from_germ (hu : avoids u) (σ : K →+* ℂ)
    (j : Functions k K →+* Space u)
    (hj : ∀ A : Params k K, j (algebraMap _ _ A) = embed u σ A)
    {F : Family k K} (hn : F ≠ 0) {y : Point k → K}
    (hy : ∀ᶠ z in (u : Filter (Point k)), (specialize F z).IsRoot (y z)) :
    ∃ s : Functions k K, j s = Germ.ofFun (σ ∘ y) := by
  let φ : Functions k ℚ →+* Space u := IsFractionRing.lift (injective u hu rat)
  have hφ : φ.comp (algebraMap (Params k ℚ) _) = embed u rat :=
    by apply RingHom.ext; intro A; exact IsFractionRing.lift_algebraMap (K := Functions k ℚ) (injective u hu rat) A
  let : Algebra (Functions k ℚ) (Space u) := φ.toAlgebra
  let B := Module.finBasis ℚ K
  have hc (i : Fin (Module.finrank ℚ K)) :
      ∃ s : Functions k K, j s = Germ.ofFun (fun z => rat (B.traceDual.repr (y z) i)) := by
    obtain ⟨r,hr⟩ := trace_germ u hu hφ hn hy (B i)
    obtain ⟨s,hs⟩ := extend_from_rat u σ j hj φ hφ r
    refine ⟨s,hs.trans ?_⟩
    change φ r = Germ.ofFun (fun z => rat (Algebra.trace ℚ K (y z * B i))) at hr
    simpa only [Module.Basis.traceDual_repr_apply,Algebra.traceForm_apply] using hr
  choose r hr using hc
  let c := fun i => MvPolynomial.C (σ := Fin k) (B.traceDual i)
  refine ⟨∑ i, r i * algebraMap _ _ (c i),?_⟩
  have he : σ ∘ y = ∑ i, (fun z => rat (B.traceDual.repr (y z) i)) *
      (fun _ : Point k => σ (B.traceDual i)) := by
    have hσ : σ.comp (algebraMap ℚ K) = rat := Subsingleton.elim _ _
    have hσ' (x) : σ (algebraMap ℚ K x) = rat x := DFunLike.congr_fun hσ x
    funext z
    have hB := congrArg σ (B.traceDual.sum_repr (y z))
    simpa only [Function.comp_apply, Finset.sum_apply, Pi.mul_apply, map_sum,
      Algebra.smul_def, map_mul,hσ'] using hB.symm
  rw [map_sum, he]
  simp only [map_mul,hj,hr, c,embed_eq, MvPolynomial.eval₂Hom_C]
  exact (map_sum (Germ.coeRingHom _) _ _).symm

theorem descends_cover (F : Family k K) (hi : Irreducible (generic F)) (hd : 2 ≤ F.natDegree) :
    PolyThin ℚ {z | ∃ y : K, (specialize F z).IsRoot y} := by
  by_contra ht
  obtain ⟨u,hu,hy⟩ := witness ht
  let y := fun z : Point k => if h : ∃ y, (specialize F z).IsRoot y then h.choose else 0
  have hy' : ∀ᶠ z in (u : Filter (Point k)), (specialize F z).IsRoot (y z) := by
    filter_upwards [hy] with z hz
    change ∃ y : K, (specialize F z).IsRoot y at hz
    rw [show y z = hz.choose from dite_eq_left hz]
    exact hz.choose_spec
  let σ := (IsAlgClosed.lift : K →ₐ[ℚ] ℂ).toRingHom
  let j : Functions k K →+* Space u := IsFractionRing.lift (injective u hu σ)
  have hj (A : Params k K) : j (algebraMap _ _ A) = embed u σ A :=
    IsFractionRing.lift_algebraMap (injective u hu σ) _
  have hn : F ≠ 0 := fun h => hi.ne_zero (by rw [generic,h,Polynomial.map_zero])
  obtain ⟨s,hs⟩ := root_from_germ u hu σ j hj hn hy'
  have hr : (generic F).IsRoot s := by
    apply j.injective
    have hje : j.comp (algebraMap (Params k K) _) = embed u σ := RingHom.ext hj
    rw [generic,eval_map,hom_eval₂, hje, hs,map_zero]
    exact (specialization u σ F y).mpr hy'
  apply hi.not_isUnit
  have hg := dvd_iff_isRoot.mpr hr
  obtain ⟨Q,hQ⟩ := hg
  have hd' := generic_degree F
  rw [hQ,natDegree_mul (X_sub_C_ne_zero _) (by intro hz; exact hi.ne_zero (hQ.trans
    (by rw [hz,mul_zero]))),natDegree_X_sub_C] at hd'
  rcases hi.isUnit_or_isUnit hQ with h | h
  · have := natDegree_eq_zero_of_isUnit h
    rw [natDegree_X_sub_C] at this
    omega
  · have := natDegree_eq_zero_of_isUnit h
    omega

theorem descends_closed (A : Params k K) (hn : A ≠ 0) :
    PolyThin ℚ {z | MvPolynomial.eval (fun i => (z i : K)) A = 0} := by
  by_contra ht
  obtain ⟨u,hu,hz⟩ := witness ht
  let σ := (IsAlgClosed.lift : K →ₐ[ℚ] ℂ).toRingHom
  apply hn
  apply injective u hu σ
  rw [map_zero]
  change Germ.ofFun (points σ A) = Germ.ofFun (fun _ : Point k => (0:ℂ))
  apply Germ.coe_eq.mpr
  filter_upwards [hz] with z h
  change MvPolynomial.eval (fun i => (z i : K)) A = 0 at h
  change σ (MvPolynomial.eval (fun i => (z i : K)) A) = 0
  rw [h,map_zero]

theorem thin_descent (k : ℕ) : ThinDescent k := by
  intro L _ _ T ht
  induction ht with
  | closed A ha => exact descends_closed A ha
  | cover F hi hd => exact descends_cover F hi hd
  | union _ _ hs ht => exact .union hs ht
  | subset _ h ht => exact .subset ht h

end RPH.Descent
