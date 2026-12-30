module

public import RPH.PointNormalization
public import RPH.PointDescent

@[expose] public section


/-! A failed regularity test gives a thin image of all points of a
normal affine source, also on descent to any finite separable subfield. -/
noncomputable section
open scoped Classical
open IntermediateField Module
namespace RPH.Pointwise
variable {k : ℕ} {K L A : Type} [Field K] [Field L] [CommRing A]
  [Algebra K A] [Algebra K L] [Algebra A L] [IsScalarTower K A L] [IsFractionRing A L]
  [IsIntegrallyClosed A]
local notation "R₀" => Params k K
local notation "D₀" => Functions k K

def image (Y : Fin k → A) : Set (Fin k → K) :=
  {z | ∃ φ : A →ₐ[K] K, ∀ i, φ (Y i) = z i}

theorem generically_finite [CharZero K] (Y : Fin k → A) (v : Fin k → L)
    (hv : ∀ i, algebraMap A L (Y i) = v i)
    (hy : AlgebraicIndependent K v) (x : L)
    (hx : IsAlgebraic (adjoin K (Set.range v)) x)
    (hn : x ∉ adjoin K (Set.range v)) : Covers.GeometricThin K (image Y) := by
  let D := adjoin K (Set.range v)
  let E := D⟮x⟯
  let e : D₀ ≃+* D := hy.aevalEquivField.toRingEquiv
  let _ : Algebra R₀ A := (MvPolynomial.aeval Y).toRingHom.toAlgebra
  let _ : Algebra D₀ E := ((algebraMap D E).comp e.toRingHom).toAlgebra
  let _ : Algebra R₀ E := ((algebraMap D₀ E).comp (algebraMap R₀ D₀)).toAlgebra
  have : IsScalarTower R₀ D₀ E := .of_algebraMap_eq' rfl
  have : FiniteDimensional D E := adjoin.finiteDimensional hx.isIntegral
  have he : finrank D₀ E = finrank D E :=
    Algebra.finrank_eq_of_equiv_equiv e (RingEquiv.refl E) (RingHom.ext fun _ => rfl)
  have hu : 2 ≤ finrank D₀ E := by
    rw [he]
    have h₁ : finrank D E ≠ 1 := by
      intro h
      obtain ⟨a,ha⟩ := (IntermediateField.mem_bot.mp
        (finrank_adjoin_simple_eq_one_iff.mp h))
      exact hn (ha ▸ a.property)
    have h₂ : 0 < finrank D E := finrank_pos
    omega
  have : FiniteDimensional D₀ E := Module.finite_of_finrank_pos (by omega)
  have ht : (algebraMap A L).comp (algebraMap R₀ A) =
      (MvPolynomial.aeval v).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change algebraMap A L (MvPolynomial.aeval Y (MvPolynomial.C c)) =
        MvPolynomial.aeval v (MvPolynomial.C c)
      rw [MvPolynomial.aeval_C,MvPolynomial.aeval_C,← IsScalarTower.algebraMap_apply]
    intro i
    change algebraMap A L (MvPolynomial.aeval Y (MvPolynomial.X i)) =
      MvPolynomial.aeval v (MvPolynomial.X i)
    rw [MvPolynomial.aeval_X,MvPolynomial.aeval_X,hv]
  apply Covers.GeometricThin.subset (factor_image (A := A) hu E.val.toRingHom ?_)
  · rintro z ⟨φ,hφ⟩
    refine ⟨φ.toRingHom,?_⟩
    apply MvPolynomial.ringHom_ext
    · intro c
      change φ (MvPolynomial.aeval Y (MvPolynomial.C c)) = MvPolynomial.eval z (MvPolynomial.C c)
      rw [MvPolynomial.aeval_C,AlgHom.commutes,MvPolynomial.eval_C]
      rfl
    intro i
    change φ (MvPolynomial.aeval Y (MvPolynomial.X i)) = MvPolynomial.eval z (MvPolynomial.X i)
    rw [MvPolynomial.aeval_X,MvPolynomial.eval_X,hφ]
  rw [ht]
  exact RingHom.ext fun r => hy.aevalEquivField_algebraMap_apply_coe r


omit [IsIntegrallyClosed A] in
theorem evaluation (φ : A →ₐ[K] K) (Y : Fin k → A) (z : Fin k → K)
    (hz : ∀ i, φ (Y i) = z i) (p : R₀) :
    φ (MvPolynomial.aeval Y p) = MvPolynomial.eval z p := by
  have e : φ.toRingHom.comp (MvPolynomial.aeval Y).toRingHom = MvPolynomial.eval z := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change φ (MvPolynomial.aeval Y (MvPolynomial.C c)) = MvPolynomial.eval z (MvPolynomial.C c)
      rw [MvPolynomial.aeval_C,AlgHom.commutes,MvPolynomial.eval_C]
      rfl
    intro i
    change φ (MvPolynomial.aeval Y (MvPolynomial.X i)) = MvPolynomial.eval z (MvPolynomial.X i)
    rw [MvPolynomial.aeval_X,MvPolynomial.eval_X,hz]
  exact DFunLike.congr_fun e p

def Good (K : Type) [Field K] [Algebra K L] (v : Fin k → L) : Prop :=
  AlgebraicIndependent K v ∧
    ∀ x : L, IsAlgebraic (adjoin K (Set.range v)) x → x ∈ adjoin K (Set.range v)

theorem thin [CharZero K] (Y : Fin k → A) (v : Fin k → L)
    (hv : ∀ i, algebraMap A L (Y i) = v i) (h : ¬Good K v) :
    Covers.GeometricThin K (image Y) := by
  by_cases hy : AlgebraicIndependent K v
  · have hn : ¬∀ x : L, IsAlgebraic (adjoin K (Set.range v)) x → x ∈ adjoin K (Set.range v) :=
      fun hs => h ⟨hy,hs⟩
    push Not at hn
    obtain ⟨x,hx,hne⟩ := hn
    exact generically_finite Y v hv hy x hx hne
  rw [algebraicIndependent_iff_injective_aeval,injective_iff_map_eq_zero] at hy
  push Not at hy
  obtain ⟨p,hp,hne⟩ := hy
  have he : (IsScalarTower.toAlgHom K A L).comp (MvPolynomial.aeval Y) =
      MvPolynomial.aeval v := by
    ext i
    simp [hv]
  have h0 : MvPolynomial.aeval Y p = 0 := by
    apply IsFractionRing.injective A L
    rw [map_zero]
    exact (DFunLike.congr_fun he p).trans hp
  refine comparison.mpr (.subset (.closed p hne) ?_)
  rintro z ⟨φ,hφ⟩
  exact (evaluation φ Y z hφ p).symm.trans ((congrArg φ h0).trans (map_zero φ))

theorem descend (B : Type) [Field B] [Algebra B K] [FiniteDimensional B K] [CharZero K]
    (Y : Fin k → A) (v : Fin k → L)
    (hv : ∀ i, algebraMap A L (Y i) = v i) (h : ¬Good K v) :
    Covers.GeometricThin B (Extension.includePoint K ⁻¹' (image Y)) := by
  have : CharZero B := ⟨fun _ _ h => Nat.cast_injective (R := K)
    (by simpa using congrArg (algebraMap B K) h)⟩
  exact Extension.descent (thin Y v hv h)

end RPH.Pointwise

