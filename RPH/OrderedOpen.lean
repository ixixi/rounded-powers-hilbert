module

public import Mathlib.RingTheory.Smooth.IntegralClosure
public import Mathlib.RingTheory.Unramified.LocalRing
public import Mathlib.RingTheory.Artinian.Ring
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import RPH.RegularAffine

@[expose] public section


/-! Connected finite étale covers of an integrally closed affine
domain are integral. Idempotents of the generic fibre descend by
smooth base change of integral closure. -/
noncomputable section
open Polynomial TensorProduct PrimeSpectrum
open scoped Classical
namespace RPH.Ordered
variable {R B : Type} [CommRing R] [CommRing B]

theorem connected_idempotent [ConnectedSpace (PrimeSpectrum B)] (x : B)
    (hx : IsIdempotentElem x) : x = 0 ∨ x = 1 := by
  let e := isIdempotentElemEquivClopens (R := B)
  let U := e ⟨x,hx⟩
  by_cases h : (↑U : Set (PrimeSpectrum B)).Nonempty
  · right
    have hu : U = ⊤ := SetLike.ext' (U.isClopen.eq_univ h)
    exact congrArg Subtype.val ((e.symm_apply_apply _).symm.trans
      ((congrArg e.symm hu).trans isIdempotentElemEquivClopens_symm_top))
  left
  have hu : U = ⊥ := SetLike.ext' (Set.not_nonempty_iff_eq_empty.mp h)
  exact congrArg Subtype.val ((e.symm_apply_apply _).symm.trans
    ((congrArg e.symm hu).trans isIdempotentElemEquivClopens_symm_bot))

theorem reduced_domain [IsArtinianRing B] [IsReduced B] [Nontrivial B]
    (h : ∀ x : B, IsIdempotentElem x → x = 0 ∨ x = 1) : IsDomain B := by
  let e := IsArtinianRing.equivPi B
  have : NoZeroDivisors B := by
    constructor
    intro x y hxy
    let v : ∀ m : MaximalSpectrum B, B ⧸ m.asIdeal :=
      fun m => if e x m = 0 then 0 else 1
    have hv : IsIdempotentElem (e.symm v) := by
      rw [IsIdempotentElem,← map_mul]
      congr 1
      funext m
      simp [v]
    rcases h _ hv with hz|ho
    · left
      apply e.injective
      have hv' : v = 0 := by simpa using congrArg e hz
      rw [map_zero]
      funext m
      by_contra hn
      have hm := congrFun hv' m
      simp [v] at hm
      exact hn hm
    right
    apply e.injective
    have hv' : v = 1 := by simpa using congrArg e ho
    rw [map_zero]
    funext m
    have hn : e x m ≠ 0 := by
      intro hh
      have hm := congrFun hv' m
      simp [v,hh] at hm
    have hp := congrArg e hxy
    rw [map_mul,map_zero] at hp
    exact (mul_eq_zero.mp (congrFun hp m)).resolve_left hn
  exact NoZeroDivisors.to_isDomain _

theorem idempotent_integral (R : Type) [CommRing R] [Algebra R B] {x : B}
    (hx : IsIdempotentElem x) : IsIntegral R x := by
  refine ⟨X * (X - C 1), monic_X.mul (monic_X_sub_C _), ?_⟩
  simp [mul_sub, hx.eq]

theorem descend_integral (R B K : Type) [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [CommRing B] [Algebra R B] [Algebra.Smooth R B] [Field K] [Algebra R K] [IsFractionRing R K]
    (x : B ⊗[R] K) (hx : IsIntegral B x) :
    ∃ b : B, algebraMap B (B ⊗[R] K) b = x := by
  have h := TensorProduct.toIntegralClosure_bijective_of_smooth (R := R) (S := B) (B := K)
  obtain ⟨y,hy⟩ := h.surjective ⟨x,hx⟩
  rw [← show (TensorProduct.toIntegralClosure R B K y).val = x from congrArg Subtype.val hy]
  clear hx hy x
  induction y with
  | add y z ih₁ ih₂ =>
    obtain ⟨b,hb⟩ := ih₁
    obtain ⟨c,hc⟩ := ih₂
    exact ⟨b+c,by rw [map_add,map_add,hb,hc];rfl⟩
  | tmul b c =>
    obtain ⟨r,hr⟩ := IsIntegrallyClosed.isIntegral_iff.mp c.property
    refine ⟨r • b,?_⟩
    change (r • b) ⊗ₜ[R] (1:K) = b ⊗ₜ[R] c.val
    rw [← hr,smul_tmul,Algebra.smul_def r,mul_one]

theorem connected_etale (R B : Type) [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [CommRing B] [Nontrivial B] [Algebra R B] [Algebra.Etale R B] [Module.Finite R B]
    [ConnectedSpace (PrimeSpectrum B)] : IsDomain B := by
  let K := FractionRing R
  let j := algebraMap B (B ⊗[R] K)
  have hj : Function.Injective j :=
    Algebra.TensorProduct.includeLeft_injective (S := B) (IsFractionRing.injective R K)
  let e := Algebra.TensorProduct.comm R B K
  let i := e.toRingEquiv.toRingHom.comp j
  have hi : Function.Injective i := e.injective.comp hj
  have : Nontrivial (K ⊗[R] B) := hi.nontrivial
  have : IsReduced (K ⊗[R] B) := Algebra.FormallyUnramified.isReduced_of_field K _
  have : IsArtinianRing (K ⊗[R] B) := IsArtinianRing.of_finite K _
  suffices IsDomain (K ⊗[R] B) from hi.isDomain i
  apply reduced_domain
  intro x hx
  have h : IsIdempotentElem (e.symm x) := hx.map _
  obtain ⟨b,hb⟩ := descend_integral R B K _ (idempotent_integral B h)
  have he : i b = x := (congrArg e hb).trans (e.apply_symm_apply _)
  have ht : IsIdempotentElem b := hi (by rw [map_mul,he,hx.eq])
  rw [← he]
  rcases connected_idempotent b ht with h₀|h₁
  · exact Or.inl (by rw [h₀,map_zero])
  · exact Or.inr (by rw [h₁,map_one])

open scoped nonZeroDivisors

theorem open_injective (T R S : Type) [Field T] [Field S] [Algebra T S]
    [CommRing R] [IsDomain R] [Algebra T R] (r : R) (hr : r ≠ 0)
    (C : Type) [CommRing C] [Algebra (R ⊗[T] S) C]
    [IsLocalization.Away (algebraMap R (R ⊗[T] S) r) C] :
    Function.Injective (algebraMap (R ⊗[T] S) C) := by
  refine IsLocalization.injective C (M := Submonoid.powers (algebraMap R (R ⊗[T] S) r)) ?_
  rintro _ ⟨n,rfl⟩
  change algebraMap R (R ⊗[T] S) r ^ n ∈ (R ⊗[T] S)⁰
  rw [← map_pow,mem_nonZeroDivisors_iff]
  constructor <;> intro z hz
  · rw [← Algebra.smul_def] at hz
    exact (smul_eq_zero.mp hz).resolve_left (pow_ne_zero n hr)
  rw [mul_comm] at hz
  rw [← Algebra.smul_def] at hz
  exact (smul_eq_zero.mp hz).resolve_left (pow_ne_zero n hr)

theorem connected_open (T R S : Type) [Field T] [Field S] [Algebra T S]
    [CommRing R] [IsDomain R] [Algebra T R] (r : R) (hr : r ≠ 0)
    (C D : Type) [CommRing C] [Nontrivial C] [Algebra (R ⊗[T] S) C]
    [IsLocalization.Away (algebraMap R (R ⊗[T] S) r) C]
    [CommRing D] [IsDomain D] [IsIntegrallyClosed D] [Algebra D C]
    [Algebra.Etale D C] [Module.Finite D C] [ConnectedSpace (PrimeSpectrum C)] :
    IsDomain (R ⊗[T] S) := by
  have := connected_etale D C
  exact (open_injective T R S r hr C).isDomain (algebraMap (R ⊗[T] S) C)

theorem open_iff (T R L S : Type) [Field T] [Field L] [CharZero L] [CommRing R]
    [IsDomain R] [Field S] [Algebra T R] [Algebra T L] [Algebra T S] [IsAlgClosure T S]
    [Algebra R L] [IsScalarTower T R L] [IsFractionRing R L]
    (r : R) (hr : r ≠ 0)
    (C D : Type) [CommRing C] [Nontrivial C] [Algebra (R ⊗[T] S) C]
    [IsLocalization.Away (algebraMap R (R ⊗[T] S) r) C]
    [CommRing D] [IsDomain D] [IsIntegrallyClosed D] [Algebra D C]
    [Algebra.Etale D C] [Module.Finite D C] :
    GeometricField.RelClosed T L ↔ ConnectedSpace (PrimeSpectrum C) := by
  rw [← GeometricField.generic_iff S,← GeometricField.localize_iff T R L S]
  constructor
  · intro h
    have : IsDomain C := IsLocalization.isDomain_of_le_nonZeroDivisors C
      (M := Submonoid.powers (algebraMap R (R ⊗[T] S) r))
      (fun z hz => by
        obtain ⟨n,rfl⟩ := hz
        exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n (by
          exact (map_ne_zero_iff _ (Algebra.TensorProduct.includeLeft_injective
            (S := R) (algebraMap T S).injective)).mpr hr)))
    infer_instance
  intro h
  exact connected_open T R S r hr C D
end RPH.Ordered
