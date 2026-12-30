module

public import RPH.PointGerm
public import RPH.PointComparison

@[expose] public section


/-! Descent along any finite separable extension on the whole of affine
space. Trace-dual coordinates descend every possible algebraic lift. -/
noncomputable section
open scoped Classical
open Filter Polynomial
namespace RPH.Pointwise.Extension
variable {B K : Type} [Field B] [Field K] [Algebra B K]
  [FiniteDimensional B K] {k : ℕ} (u : Ultrafilter (Point B k))
attribute [local instance] constants
local notation "Ω" => AlgebraicClosure B

theorem constant_algebraic [Algebra (Functions k B) (Space u)]
    (hφ : (algebraMap (Functions k B) (Space u)).comp (algebraMap (Params k B) (Functions k B)) =
      embed u base)
    (σ : K →ₐ[B] Ω) (b : K) : IsAlgebraic (Functions k B) (constC u (σ b)) := by
  have := IsScalarTower.of_algebraMap_eq (R := B) (S := Functions k B) (A := Space u) fun q => by
    have h := DFunLike.congr_fun hφ (MvPolynomial.C q)
    rw [embed_eq,MvPolynomial.eval₂Hom_C] at h
    exact h.symm
  let j : K →ₐ[B] Space u := {
    toRingHom := (constC u).comp σ.toRingHom
    commutes' := fun q => by
      change constC u (σ (algebraMap B K q)) = constC u (algebraMap B Ω q)
      rw [σ.commutes] }
  exact ((Algebra.IsAlgebraic.isAlgebraic (R := B) b).algHom j).tower_top _

theorem root_algebraic [Algebra (Functions k B) (Space u)] (hu : avoids u)
    (hφ : (algebraMap (Functions k B) (Space u)).comp (algebraMap (Params k B) (Functions k B)) =
      embed u base)
    (σ : K →ₐ[B] Ω) {F : Family k K} (hn : F ≠ 0) {y : Point B k → K}
    (hy : ∀ᶠ z in (u : Filter (Point B k)), (F.map (MvPolynomial.eval (fun i => algebraMap B K (z i)))).IsRoot (y z)) :
    IsAlgebraic (Functions k B) (Germ.ofFun (σ ∘ y) : Space u) := by
  let A := algebraicClosure (Functions k B) (Space u)
  have hx (i : Fin k) : vars u i ∈ A := by
    have hxi := DFunLike.congr_fun hφ (MvPolynomial.X i)
    rw [embed_eq, MvPolynomial.eval₂Hom_X'] at hxi
    rw [← hxi]
    exact A.algebraMap_mem _
  have hcoeff (p : Params k K) : embed u σ p ∈ A := by
    induction p using MvPolynomial.induction_on with
    | C b =>
      rw [embed_eq, MvPolynomial.eval₂Hom_C]
      exact mem_algebraicClosure_iff.mpr (constant_algebraic u hφ σ b)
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
  exact h.restrictScalars (Functions k B)


variable [Algebra.IsSeparable B K]

theorem trace_germ [Algebra (Functions k B) (Space u)] (hu : avoids u)
    (hφ : (algebraMap (Functions k B) (Space u)).comp (algebraMap (Params k B) (Functions k B)) =
      embed u base)
    {F : Family k K} (hn : F ≠ 0) {y : Point B k → K}
    (hy : ∀ᶠ z in (u : Filter (Point B k)), (F.map (MvPolynomial.eval (fun i => algebraMap B K (z i)))).IsRoot (y z)) (b : K) :
    ∃ r : Functions k B, algebraMap _ (Space u) r =
      Germ.ofFun (fun z => base (Algebra.trace B K (y z * b))) := by
  let t := fun z => Algebra.trace B K (y z * b)
  apply rational_germ u hu hφ t
  have he : Germ.ofFun (base ∘ t) =
      ∑ σ : K →ₐ[B] Ω, (Germ.ofFun (σ ∘ y) : Space u) * constC u (σ b) := by
    have he' : base ∘ t = ∑ σ : K →ₐ[B] Ω, (σ ∘ y) * (fun _ => σ b) := by
      funext z
      simp [Function.comp_apply, t, base, trace_eq_sum_embeddings Ω,Finset.sum_apply]
    rw [he']
    exact map_sum (Germ.coeRingHom _) _ _
  rw [he, ← mem_algebraicClosure_iff]
  apply IntermediateField.sum_mem
  intro σ _
  apply IntermediateField.mul_mem
  · exact mem_algebraicClosure_iff.mpr (root_algebraic u hu hφ σ hn hy)
  exact mem_algebraicClosure_iff.mpr (constant_algebraic u hφ σ b)


omit [FiniteDimensional B K] [Algebra.IsSeparable B K] in
theorem extend_from_rat (σ : K →ₐ[B] Ω) (j : Functions k K →+* Space u)
    (hj : ∀ A : Params k K, j (algebraMap _ _ A) = embed u σ A)
    (φ : Functions k B →+* Space u)
    (hφ : φ.comp (algebraMap (Params k B) _) = embed u base) (r : Functions k B) :
    ∃ s : Functions k K, j s = φ r := by
  let f : Params k B →+* Params k K := MvPolynomial.map (algebraMap B K)
  have he : (embed u σ).comp f = embed u base := by
    apply MvPolynomial.ringHom_ext
    · intro x
      simp [f,embed_eq]
    · intro i; simp [f,embed_eq]
  have h (A : Params k B) : j (algebraMap _ _ (f A)) = φ (algebraMap _ _ A) :=
    (hj _).trans (DFunLike.congr_fun (he.trans hφ.symm) A)
  obtain ⟨A,B,_,rfl⟩ := IsFractionRing.div_surjective (Params k B) r
  exact ⟨algebraMap _ _ (f A) / algebraMap _ _ (f B), by rw [map_div₀,map_div₀,h,h]⟩

set_option maxHeartbeats 650000 in
theorem root_from_germ (hu : avoids u) (σ : K →ₐ[B] Ω)
    (j : Functions k K →+* Space u)
    (hj : ∀ A : Params k K, j (algebraMap _ _ A) = embed u σ A)
    {F : Family k K} (hn : F ≠ 0) {y : Point B k → K}
    (hy : ∀ᶠ z in (u : Filter (Point B k)), (F.map (MvPolynomial.eval (fun i => algebraMap B K (z i)))).IsRoot (y z)) :
    ∃ s : Functions k K, j s = Germ.ofFun (σ ∘ y) := by
  let φ : Functions k B →+* Space u := IsFractionRing.lift (injective u hu base)
  have hφ : φ.comp (algebraMap (Params k B) _) = embed u base :=
    by apply RingHom.ext; intro A; exact IsFractionRing.lift_algebraMap (K := Functions k B) (injective u hu base) A
  let : Algebra (Functions k B) (Space u) := φ.toAlgebra
  let D := Module.finBasis B K
  have hc (i : Fin (Module.finrank B K)) :
      ∃ s : Functions k K, j s = Germ.ofFun (fun z => base (D.traceDual.repr (y z) i)) := by
    obtain ⟨r,hr⟩ := trace_germ u hu hφ hn hy (D i)
    obtain ⟨s,hs⟩ := extend_from_rat u σ j hj φ hφ r
    refine ⟨s,hs.trans ?_⟩
    change φ r = Germ.ofFun (fun z => base (Algebra.trace B K (y z * D i))) at hr
    simpa only [Module.Basis.traceDual_repr_apply,Algebra.traceForm_apply] using hr
  choose r hr using hc
  let c := fun i => MvPolynomial.C (σ := Fin k) (D.traceDual i)
  refine ⟨∑ i, r i * algebraMap _ _ (c i),?_⟩
  have he : σ ∘ y = ∑ i, (fun z => base (D.traceDual.repr (y z) i)) *
      (fun _ : Point B k => σ (D.traceDual i)) := by
    have hσ : σ.toRingHom.comp (algebraMap B K) = (base (B := B)).toRingHom := RingHom.ext σ.commutes
    have hσ' (x) : σ (algebraMap B K x) = base x := DFunLike.congr_fun hσ x
    funext z
    have hB := congrArg σ (D.traceDual.sum_repr (y z))
    simpa only [Function.comp_apply, Finset.sum_apply, Pi.mul_apply, map_sum,
      Algebra.smul_def, map_mul,hσ'] using hB.symm
  rw [map_sum, he]
  simp only [map_mul,hj,hr, c,embed_eq, MvPolynomial.eval₂Hom_C]
  exact (map_sum (Germ.coeRingHom _) _ _).symm

theorem descends_cover (F : Family k K) (hi : Irreducible (generic F)) (hd : 2 ≤ F.natDegree) :
    Test B {z | ∃ y : K, (F.map (MvPolynomial.eval (fun i => algebraMap B K (z i)))).IsRoot y} := by
  by_contra ht
  obtain ⟨u,hu,hy⟩ := witness ht
  let y := fun z : Point B k => if h : ∃ y, (F.map (MvPolynomial.eval (fun i => algebraMap B K (z i)))).IsRoot y then h.choose else 0
  have hy' : ∀ᶠ z in (u : Filter (Point B k)), (F.map (MvPolynomial.eval (fun i => algebraMap B K (z i)))).IsRoot (y z) := by
    filter_upwards [hy] with z hz
    change ∃ y : K, (F.map (MvPolynomial.eval (fun i => algebraMap B K (z i)))).IsRoot y at hz
    rw [show y z = hz.choose from dite_eq_left hz]
    exact hz.choose_spec
  let σ := (IsAlgClosed.lift : K →ₐ[B] Ω)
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

omit [Algebra.IsSeparable B K] in
theorem descends_closed (A : Params k K) (hn : A ≠ 0) :
    Test B {z | MvPolynomial.eval (fun i => algebraMap B K (z i)) A = 0} := by
  by_contra ht
  obtain ⟨u,hu,hz⟩ := witness ht
  let σ := (IsAlgClosed.lift : K →ₐ[B] Ω)
  apply hn
  apply injective u hu σ
  rw [map_zero]
  change Germ.ofFun (points σ A) = Germ.ofFun (fun _ : Point B k => (0:Ω))
  apply Germ.coe_eq.mpr
  filter_upwards [hz] with z h
  change MvPolynomial.eval (fun i => algebraMap B K (z i)) A = 0 at h
  change σ (MvPolynomial.eval (fun i => algebraMap B K (z i)) A) = 0
  rw [h,map_zero]


def includePoint (K : Type) [Field K] [Algebra B K] (z : Point B k) :=
  fun i => algebraMap B K (z i)

theorem polynomial_descent {T : Set (Point K k)} (h : Test K T) :
    Test B (includePoint K ⁻¹' T) := by
  induction h with
  | closed A ha => exact descends_closed A ha
  | cover F hi hd => exact descends_cover F hi hd
  | union _ _ i j => exact .union i j
  | subset _ h i => exact .subset i (Set.preimage_mono h)

theorem descent {T : Set (Point K k)} (h : Covers.GeometricThin K T) :
    Covers.GeometricThin B (includePoint K ⁻¹' T) :=
  comparison.mpr (polynomial_descent (comparison.mp h))

end RPH.Pointwise.Extension
