module

public import RPH.OrderedGeometricResidual

@[expose] public section


/-! The base after removing the forbidden locus is normal and has
a faithful complex point. Coefficient paths lift with fixed endpoints. -/
noncomputable section
open scoped nonZeroDivisors
namespace RPH.Ordered.Geometric
variable {s d : ℕ} {S : Type} [Field S] {D : Type} [CommRing D]

def Allows (hd : d ≤ s) (r : Params s ℂ) (i : Params s ℂ →+* D) (φ : D →+* ℂ) : Prop :=
  ∀ {B : Type} [CommRing B] (a : ℂ →+* B) (f : Params s ℂ →+* B),
    f.comp (first hd) = (a.comp (φ.comp i)).comp (first hd) → IsUnit (f r) →
    ∃ b : D →+* B, b.comp i = f ∧ ∀ e : B →+* ℂ, e.comp a = RingHom.id ℂ →
      e.comp f = φ.comp i → e.comp b = φ

theorem allows (hd : d ≤ s) (r : Params s ℂ) (j : Params d ℂ →+* S)
    [Algebra (Residual d s S) D] [IsLocalization.Away (freeze hd j r) D]
    (φ : D →+* ℂ) : Allows hd r ((algebraMap _ D).comp (freeze hd j)) φ := by
  let k := freeze hd j
  let l := algebraMap (Residual d s S) D
  have sq := remaining hd j
  intro B _ a f h hf
  let c := ((a.comp φ).comp l).comp MvPolynomial.C
  have he : f.comp (first hd) = c.comp j := by
    change _ = ((((a.comp φ).comp l).comp MvPolynomial.C).comp j)
    rw [RingHom.comp_assoc,← sq.comm]
    exact h
  obtain ⟨g,hg,hc⟩ := sq.lift f c he
  have hu : IsUnit (g (k r)) := by
    change IsUnit ((g.comp (freeze hd j)) r)
    rwa [hg]
  let b : D →+* B := IsLocalization.Away.lift (k r) hu
  have hb : b.comp l = g := RingHom.ext (IsLocalization.Away.lift_eq _ hu)
  refine ⟨b,?_,?_⟩
  · rw [← RingHom.comp_assoc,hb,hg]
  intro e ea ef
  apply IsLocalization.ringHom_ext (Submonoid.powers (k r))
  change (e.comp b).comp l = φ.comp l
  rw [RingHom.comp_assoc,hb]
  apply sq.ext
  · rw [RingHom.comp_assoc,hg,ef];rfl
  rw [RingHom.comp_assoc,hc]
  change (((e.comp a).comp φ).comp l).comp MvPolynomial.C = _
  rw [ea];rfl

theorem residual_point (hd : d ≤ s) (r : Params s ℂ) (j : Params d ℂ →+* S)
    (hj : letI := j.toAlgebra; Algebra.IsAlgebraic (Params d ℂ) S)
    (p : Params s ℂ →+* ℂ) (hp : Function.Injective p) (hr : r ≠ 0)
    (σ : S →+* ℂ) (he : p.comp (first hd) = σ.comp j)
    [Algebra (Residual d s S) D] [IsLocalization.Away (freeze hd j r) D] :
    ∃ φ : D →+* ℂ, Function.Injective φ ∧ φ.comp ((algebraMap _ D).comp (freeze hd j)) = p := by
  obtain ⟨q,hq,_⟩ := (remaining hd j).lift p σ he
  have hi := residual_injective hd j hj q (by rwa [hq])
  have hn : q (freeze hd j r) ≠ 0 := by
    change (q.comp (freeze hd j)) r ≠ 0
    rw [hq]; exact (map_ne_zero_iff _ hp).mpr hr
  let M := Submonoid.powers (freeze hd j r)
  have hu (x : M) : IsUnit (q x.val) := by
    obtain ⟨_,n,rfl⟩ := x
    simpa using (isUnit_iff_ne_zero.mpr hn).pow n
  let φ : D →+* ℂ := IsLocalization.lift hu
  have e : φ.comp (algebraMap _ D) = q := IsLocalization.lift_comp hu
  refine ⟨φ,(IsLocalization.lift_injective_iff hu).mpr ?_,by rw [← RingHom.comp_assoc,e,hq]⟩
  intro a b
  exact ⟨fun h => by rw [← e]; exact congrArg φ h,fun h => congrArg _ (hi h)⟩

theorem residual_normal (hd : d ≤ s) (r : Params s ℂ) (j : Params d ℂ →+* S)
    [Algebra (Residual d s S) D] [IsLocalization.Away (freeze hd j r) D]
    (φ : D →+* ℂ) (hi : Function.Injective φ) : IsDomain D ∧ IsIntegrallyClosed D := by
  have := hi.isDomain φ
  have : UniqueFactorizationMonoid D :=
    UniqueFactorizationMonoid.of_isLocalization (Submonoid.powers (freeze hd j r)) D
  exact ⟨inferInstance,UniqueFactorizationMonoid.instIsIntegrallyClosed⟩

end RPH.Ordered.Geometric
