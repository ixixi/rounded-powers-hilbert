module

public import RPH.RegularAffine
public import RPH.FreeClosureInv

@[expose] public section


/-! The common power substitution on a rational function field
represents adjoining the indicated roots of its coordinates. -/
noncomputable section
open scoped Classical nonZeroDivisors
open MvPolynomial RPH.Coordinate
namespace RPH.GeometricField
variable {s n : ℕ} {B : Type} [CommRing B]

theorem multiple (hn : 0 < n) {p : Params s ℂ} (hp : p ≠ 0) :
    ∃ q : Params s ℂ, q ≠ 0 ∧ p ∣ expand n q := by
  let D := (expand n (σ := Fin s) (R := ℂ)).range
  have hi : IsIntegral D p := by
    clear hp
    induction p using MvPolynomial.induction_on with
    | C c =>
      exact isIntegral_algebraMap (R := D) (A := Params s ℂ)
        (x := ⟨C c,⟨C c,expand_C _ _⟩⟩)
    | add _ _ a b => exact a.add b
    | mul_X p i h =>
      exact h.mul (IsIntegral.of_pow hn (isIntegral_algebraMap (R := D) (A := Params s ℂ)
        (x := ⟨X i ^ n, ⟨X i,expand_X _ i⟩⟩)))
  obtain ⟨d,hd,hpd⟩ := hi.isAlgebraic.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero hp)
  obtain ⟨q,hq⟩ := d.property
  exact ⟨q,fun hq0 => hd (Subtype.ext (hq.symm.trans (by rw [hq0,map_zero];rfl))),hq.symm ▸ hpd⟩

def upward (hn : 0 < n) : F s →ₐ[ℂ] F s :=
  IsFractionRing.liftAlgHom (g := (IsScalarTower.toAlgHom ℂ (Params s ℂ) (F s)).comp (expand n))
    (by exact (IsFractionRing.injective _ _).comp (expand_injective hn))

theorem lift_apply {g : Params s ℂ →ₐ[ℂ] F s} (hg : Function.Injective g)
    (p : Params s ℂ) : IsFractionRing.liftAlgHom hg (pol p) = g p := by
  rw [IsFractionRing.liftAlgHom_apply,pol,IsFractionRing.lift_algebraMap]
  rfl

theorem upward_pol (hn : 0 < n) (p : Params s ℂ) : upward hn (pol p) = pol (expand n p) := by
  exact lift_apply (g := (IsScalarTower.toAlgHom ℂ (Params s ℂ) (F s)).comp (expand n))
    (by exact (IsFractionRing.injective _ _).comp (expand_injective hn)) p

theorem upward_var (hn : 0 < n) (i : Fin s) : upward hn (coord i) = coord i ^ n := by
  rw [coord,upward_pol,expand_X,pol,map_pow]

theorem extension (hn : 0 < n) (j : F s →+* B) (y : Fin s → B)
    (hy : ∀ i, y i ^ n = j (coord i)) :
    ∃! f : F s →+* B, f.comp (upward hn).toRingHom = j ∧ ∀ i, f (coord i) = y i := by
  let φ := eval₂Hom (j.comp (algebraMap ℂ (F s))) y
  have he : φ.comp (expand n).toRingHom = j.comp (algebraMap (Params s ℂ) (F s)) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [φ,RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
        expand_C,eval₂Hom_C]
      rfl
    · intro i
      simp only [φ,RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
        expand_X,map_pow,eval₂Hom_X',hy]
      rfl
  have hφ (p : (Params s ℂ)⁰) : IsUnit (φ p) := by
    obtain ⟨q,hq,hd⟩ := multiple hn (mem_nonZeroDivisors_iff_ne_zero.mp p.property)
    apply isUnit_of_dvd_unit (map_dvd φ hd)
    rw [show φ (expand n q) = j (pol q) from DFunLike.congr_fun he q]
    exact (isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hq)).map j
  let f : F s →+* B := IsLocalization.lift hφ
  have hf (p : Params s ℂ) : f (pol p) = φ p := IsLocalization.lift_eq _ _
  refine ⟨f,⟨?_,?_⟩,?_⟩
  · apply IsLocalization.ringHom_ext (Params s ℂ)⁰
    apply RingHom.ext
    intro p
    change f (upward hn (pol p)) = j (pol p)
    rw [upward_pol,hf]
    exact DFunLike.congr_fun he p
  · intro i
    rw [coord,hf]
    simp only [φ,eval₂Hom_X']
  rintro g ⟨hg,hx⟩
  apply IsLocalization.ringHom_ext (Params s ℂ)⁰
  apply MvPolynomial.ringHom_ext
  · intro c
    change g (pol (C c)) = f (pol (C c))
    rw [hf]
    simp only [φ,eval₂Hom_C]
    have ht := DFunLike.congr_fun hg (pol (C c))
    change g (upward hn (pol (C c))) = j _ at ht
    rw [upward_pol,expand_C] at ht
    exact ht
  intro i
  change g (coord i) = f (pol (X i))
  rw [hx,hf]
  simp only [φ,eval₂Hom_X']

end RPH.GeometricField
