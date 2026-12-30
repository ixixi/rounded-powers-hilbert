module

public import RPH.PointEquation

@[expose] public section


/-! A generic ultrafilter on the nonthin locus of a field. -/
noncomputable section
open scoped Classical
open Filter Polynomial
namespace RPH.Pointwise.Extension
variable {B K : Type} [Field B] [Field K] [Algebra B K] {k : ℕ}

abbrev Point (B : Type) (k : ℕ) := Fin k → B
local notation "Ω" => AlgebraicClosure B
abbrev Space (u : Ultrafilter (Point B k)) := Germ (u : Filter (Point B k)) Ω

def avoids (u : Ultrafilter (Point B k)) : Prop :=
  ∀ T : Set (Point B k), Test B T → ∀ᶠ z in (u : Filter (Point B k)), z ∉ T

theorem witness {T : Set (Point B k)} (ht : ¬Test B T) :
    ∃ u : Ultrafilter (Point B k), avoids u ∧ ∀ᶠ z in (u : Filter (Point B k)), z ∈ T := by
  have hemp : Test B (∅ : Set (Point B k)) :=
    .subset (.closed 1 one_ne_zero) (Set.empty_subset _)
  let U : Filter (Point B k) := {
    sets := {s | Test B (T \ s)}
    univ_sets := by change Test B (T \ Set.univ); simpa using hemp
    sets_of_superset := fun hs h => Test.subset hs (Set.sdiff_subset_sdiff_right h)
    inter_sets := fun hs ht => Test.subset (Test.union hs ht)
      (by rw [Set.sdiff_inter]) }
  have : U.NeBot := by
    rw [neBot_iff, ne_eq, ← empty_mem_iff_bot]
    change ¬Test B (T \ ∅)
    simpa using ht
  refine ⟨Ultrafilter.of U, fun s hs => Ultrafilter.of_le U ?_,Ultrafilter.of_le U ?_⟩
  · change Test B (T \ {z | z ∉ s})
    exact .subset hs (by intro x h; exact not_not.mp h.2)
  · change Test B (T \ T)
    simpa using hemp

variable (u : Ultrafilter (Point B k))
def constC : Ω →+* Space u :=
  (Germ.coeRingHom _).comp (Pi.constRingHom _ Ω)

def vars (i : Fin k) : Space u := Germ.ofFun (fun z : Point B k => algebraMap B Ω (z i))

def points (σ : K →ₐ[B] Ω) : Params k K →+* (Point B k → Ω) :=
  RingHom.pi fun z => σ.toRingHom.comp (MvPolynomial.eval (fun i => algebraMap B K (z i)))

def embed (σ : K →ₐ[B] Ω) : Params k K →+* Space u :=
  (Germ.coeRingHom _).comp (points σ)

theorem embed_eq (σ : K →ₐ[B] Ω) :
    embed u σ = MvPolynomial.eval₂Hom ((constC u).comp σ.toRingHom) (vars u) := by
  apply MvPolynomial.ringHom_ext
  · intro x
    rw [MvPolynomial.eval₂Hom_C]
    change Germ.ofFun (points σ (MvPolynomial.C x)) = Germ.ofFun (fun _ : Point B k => σ x)
    apply congrArg Germ.ofFun
    funext z
    simp [points]
  · intro i
    rw [MvPolynomial.eval₂Hom_X']
    change Germ.ofFun (points σ (MvPolynomial.X i)) = Germ.ofFun (fun z : Point B k => algebraMap B Ω (z i))
    apply congrArg Germ.ofFun
    funext z
    simp [points]

theorem specialization (σ : K →ₐ[B] Ω) (F : Family k K) (y : Point B k → K) :
    eval₂ (embed u σ) (Germ.ofFun (σ ∘ y)) F = 0 ↔
    ∀ᶠ z in (u : Filter (Point B k)), (F.map (MvPolynomial.eval (fun i => algebraMap B K (z i)))).IsRoot (y z) := by
  change eval₂ ((Germ.coeRingHom _).comp (points σ)) ((Germ.coeRingHom _) (σ ∘ y)) F = 0 ↔ _
  rw [← hom_eval₂]
  change Germ.ofFun (eval₂ (points σ) (σ ∘ y) F) =
    Germ.ofFun (fun _ : Point B k => (0 : Ω)) ↔ _
  rw [Germ.coe_eq]
  apply eventually_congr
  filter_upwards with z
  change (Pi.evalRingHom _ z) (eval₂ (points σ) (σ ∘ y) F) = 0 ↔ _
  rw [hom_eval₂]
  change eval₂ (σ.toRingHom.comp (MvPolynomial.eval (fun i => algebraMap B K (z i)))) (σ.toRingHom (y z)) F = 0 ↔ _
  rw [← hom_eval₂, map_eq_zero_iff σ.toRingHom σ.injective]
  simp [IsRoot,eval_map]

abbrev constants : Algebra B (Space u) := ((constC u).comp (algebraMap B Ω)).toAlgebra

attribute [local instance] constants

abbrev base : B →ₐ[B] Ω := Algebra.ofId _ _

theorem indep (hu : avoids u) : AlgebraicIndependent B (vars u) := by
  rw [algebraicIndependent_iff_injective_aeval]
  apply (injective_iff_map_eq_zero _).mpr
  intro A ha
  by_contra h
  have he : embed u base A = 0 := by
    rw [embed_eq]
    rw [MvPolynomial.aeval_eq_eval₂Hom] at ha
    have hcomp : (constC u).comp (base (B := B)).toRingHom = algebraMap B (Space u) :=
      rfl
    rwa [hcomp]
  change Germ.ofFun (points (B := B) base A) = Germ.ofFun (fun _ : Point B k => (0:Ω)) at he
  obtain ⟨z,hz,he'⟩ := ((hu _ (.closed A h)).and (Germ.coe_eq.mp he)).exists
  exact hz ((map_eq_zero_iff (algebraMap B Ω) (algebraMap B Ω).injective).mp he')


theorem injective [FiniteDimensional B K] (hu : avoids u) (σ : K →ₐ[B] Ω) :
    Function.Injective (embed u σ) := by
  let : Algebra K (Space u) := ((constC u).comp σ.toRingHom).toAlgebra
  have := IsScalarTower.of_algebraMap_eq (R := B) (S := K) (A := Space u) fun q =>
    by
      change constC u (algebraMap B Ω q) = constC u (σ (algebraMap B K q))
      rw [σ.commutes]
  have hi := algebraicIndependent_iff_injective_aeval.mp ((indep u hu).extendScalars K)
  rw [embed_eq]
  exact hi

theorem rational_germ [Algebra (Functions k B) (Space u)] (hu : avoids u)
    (hφ : (algebraMap (Functions k B) (Space u)).comp (algebraMap (Params k B) (Functions k B)) =
      embed u base)
    (y : Point B k → B) (hy : IsAlgebraic (Functions k B) (Germ.ofFun (base ∘ y) : Space u)) :
    ∃ r : Functions k B, algebraMap _ (Space u) r = Germ.ofFun (base ∘ y) := by
  let x : Space u := Germ.ofFun (base ∘ y)
  let P := minpoly (Functions k B) x
  have hi := isAlgebraic_iff_isIntegral.mp hy
  have hp : Irreducible P := minpoly.irreducible hi
  change x ∈ (algebraMap (Functions k B) (Space u)).range
  rw [← minpoly.natDegree_eq_one_iff]
  change P.natDegree = 1
  have hh : 0 < P.natDegree := minpoly.natDegree_pos hi
  by_contra h
  have hd : 2 ≤ P.natDegree := by omega
  let F := IsLocalization.integerNormalization (nonZeroDivisors (Params k B)) P
  obtain ⟨hF,dF⟩ := Descent.denominator hp hd
  have hxy : eval₂ (algebraMap (Functions k B) (Space u)) x P = 0 := minpoly.aeval _ _
  have he := IsLocalization.integerNormalization_eval₂_eq_zero
    (nonZeroDivisors (Params k B)) _ _ hxy
  rw [hφ] at he
  obtain ⟨z,hz,hz'⟩ := ((hu _ (.cover F hF dF)).and ((specialization u base F y).mp he)).exists
  exact hz ⟨y z,hz'⟩


end RPH.Pointwise.Extension
