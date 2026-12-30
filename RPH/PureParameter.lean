module

public import RPH.PureBranch
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

@[expose] public section


/-! The pullback of a local parameter and the order of the Jacobian
along the strict transform of a ramified divisor. -/
noncomputable section
open IsLocalRing RPH.Laurent
namespace RPH.Series

/-- At a height-one point of the normalization, a generator of the
contracted prime becomes a unit times a power of a uniformizer. The
exponent is the length of the local fiber. -/
theorem parameter_power {R D : Type} [CommRing R] [CommRing D]
    [IsDomain D] [IsNoetherianRing D] [IsIntegrallyClosed D]
    [Algebra R D] [FaithfulSMul R D]
    (q : Ideal D) [q.IsPrime] (hq : q.height = 1)
    {F : R} (hF : F ≠ 0) (hc : q.under R = Ideal.span {F}) :
    ∃ π : Localization.AtPrime q, Irreducible π ∧
      ∃ u : (Localization.AtPrime q)ˣ,
        algebraMap R (Localization.AtPrime q) F = u * π ^ q.ramificationIdx R := by
  let B := Localization.AtPrime q
  have := DivisorOrder.dvr q hq B
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible B
  have hn : algebraMap R B F ≠ 0 := by
    rw [IsScalarTower.algebraMap_apply R D B]
    exact (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective D B)).mpr
      ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective R D)).mpr hF)
  obtain ⟨n,u,hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hn hπ
  have hspan : (q.under R).map (algebraMap R B) = maximalIdeal B ^ n := by
    rw [hc, Ideal.map_span, Set.image_singleton, hu, hπ.maximalIdeal_eq,
      Ideal.span_singleton_pow, Ideal.span_singleton_mul_left_unit u.isUnit]
  have he : q.ramificationIdx R = n := by
    rw [Ideal.ramificationIdx_def,hspan,IsDiscreteValuationRing.length_quotient_pow_maximalIdeal,
      ENat.toNat_natCast]
  exact ⟨π,hπ,u,by rw [he]; exact hu⟩

section Jacobian
variable {k B : Type} [CommRing k] [CommRing B] [Algebra k B]
    {ι : Type} [Fintype ι] [DecidableEq ι]

/-- This calculation works in every module of differentials. -/
theorem differential_factor {M : Type} [AddCommGroup M] [Module k M] [Module B M]
    [IsScalarTower k B M] (d : Derivation k B M)
    (u π : B) {e : ℕ} (he : 0 < e) :
    ∃ y, d (u * π ^ e) = π ^ (e - 1) • y := by
  refine ⟨u • (e • d π) + π • d u, ?_⟩
  rw [d.leibniz, d.leibniz_pow, smul_add, smul_comm (π ^ (e - 1)) u,
    smul_comm (π ^ (e - 1)) e, smul_smul (π ^ (e - 1)) π, ← pow_succ,
    Nat.sub_add_cancel he]

omit [Fintype ι] in
/-- The pullback of a top differential has a factor of order at
least e − 1 in any local trivialization. -/
theorem kahler_top_factor (k : Type) [CommRing k] [Algebra k B]
    (ω : (KaehlerDifferential k B) [⋀^ι]→ₗ[B] B)
    (x : ι → B) (i : ι) (u π : B) {e : ℕ} (he : 0 < e)
    (hx : x i = u * π ^ e) :
    π ^ (e - 1) ∣ ω (fun j => KaehlerDifferential.D k B (x j)) := by
  let v := fun j => KaehlerDifferential.D k B (x j)
  obtain ⟨y,hy⟩ := differential_factor (KaehlerDifferential.D k B) u π he
  have hi : v i = π ^ (e - 1) • y := by rw [← hy,← hx]
  refine ⟨ω (Function.update v i y), ?_⟩
  change ω v = _
  rw [← smul_eq_mul, ← ω.map_update_smul, ← hi, Function.update_eq_self]

/-- In coordinates the rows are the derivatives of the pulled-back
local functions. Only the row of the branch equation is needed. -/
theorem jacobian_factor (δ : ι → Derivation k B B)
    (x : ι → B) (i : ι) (u π : B) {e : ℕ} (he : 0 < e)
    (hx : x i = u * π ^ e) :
    π ^ (e - 1) ∣ (Matrix.of fun j t => δ t (x j)).det := by
  let A := Matrix.of fun j t => δ t (x j)
  choose y hy using fun t => differential_factor (δ t) u π he
  have hi : A i = π ^ (e - 1) • y := by
    funext t
    change δ t (x i) = π ^ (e - 1) • y t
    rw [hx,hy]
  refine ⟨(A.updateRow i y).det, ?_⟩
  change A.det = _
  rw [← Matrix.det_updateRow_smul, ← hi, Matrix.updateRow_eq_self]

theorem jacobian_order [IsDomain B] [IsDiscreteValuationRing B]
    (δ : ι → Derivation k B B)
    (x : ι → B) (i : ι) (u π : B) (hπ : Irreducible π) {e : ℕ} (he : 0 < e)
    (hx : x i = u * π ^ e) :
    ↑(e - 1) ≤ IsDiscreteValuationRing.addVal B (Matrix.of fun j t => δ t (x j)).det := by
  rw [← hπ.addVal_pow, IsDiscreteValuationRing.addVal_le_iff_dvd]
  exact jacobian_factor δ x i u π he hx
end Jacobian

section Laurent
variable {E : Type} [Field E] [CharZero E] {s l : ℕ}
    (Ω : Type) [Field Ω] [Algebra (RingOf E s l) Ω] [Algebra (TorusField E s l) Ω]
    [IsScalarTower (RingOf E s l) (TorusField E s l) Ω] [FiniteDimensional (TorusField E s l) Ω]
local notation "A₀" => RingOf E s l
local notation "D₀" => integralClosure (RingOf E s l) Ω

set_option maxHeartbeats 800000 in
/-- In the actual normalized Laurent cover one and the same π works for
all local coordinate choices with first parameter F. -/
theorem ramified_parameter (h : BranchPurity) (q : Ideal D₀) [q.IsPrime]
    (hq : q.height = 1) (hb : ¬ Algebra.IsEtaleAt A₀ q) :
    let B := Localization.AtPrime q
    let e := q.ramificationIdx A₀
    1 < e ∧ ∃ (F : A₀) (π : B) (u : Bˣ),
      Prime F ∧ q.under A₀ = Ideal.span {F} ∧ Irreducible π ∧
      algebraMap A₀ B F = u * π ^ e ∧
      ∀ (k : Type) [CommRing k] [Algebra k B] (ι : Type) [Fintype ι] [DecidableEq ι]
        (δ : ι → Derivation k B B) (x : ι → B) (i : ι),
        x i = algebraMap A₀ B F →
        π ^ (e - 1) ∣ (Matrix.of fun j t => δ t (x j)).det := by
  have := regular_laurent E s l
  have := LaurentNormal.factorial E s l
  have := LaurentNormal.finite_closure (E := E) (s := s) (l := l) Ω
  have := faithful_normalization (E := E) (s := s) (l := l) Ω
  obtain ⟨hn,hi,_⟩ := LaurentNormal.closure_normal (E := E) (s := s) (l := l) Ω
  obtain ⟨F,hF,hc⟩ := PrimePower.contraction (R := A₀) q hq
  obtain ⟨π,hπ,u,hu⟩ := parameter_power q hq hF.ne_zero hc
  have he := index_gt_one Ω h q hq hb
  refine ⟨he,F,π,u,hF,hc,hπ,hu,?_⟩
  intro k _ _ ι _ _ δ x i hx
  exact jacobian_factor δ x i u π (lt_trans zero_lt_one he) (hx.trans hu)
end Laurent

section Parameters

/-- Every choice of a parameter in the target stalk gives the same
exponent, since its extended ideal is independent of the generator. -/
theorem local_parameter_power {R D : Type} [CommRing R] [CommRing D]
    [IsDomain D] [IsNoetherianRing D] [IsIntegrallyClosed D]
    [Algebra R D] [FaithfulSMul R D]
    (q : Ideal D) [q.IsPrime] (hq : q.height = 1)
    {F : R} (hF : F ≠ 0) (hc : q.under R = Ideal.span {F}) :
    let A := Localization.AtPrime (q.under R)
    let B := Localization.AtPrime q
    let _ := Localization.AtPrime.algebraOfLiesOver (q.under R) q
    ∃ π : B, Irreducible π ∧ ∀ t : A, maximalIdeal A = Ideal.span {t} →
      ∃ w : Bˣ, algebraMap A B t = w * π ^ q.ramificationIdx R := by
  let A := Localization.AtPrime (q.under R)
  let B := Localization.AtPrime q
  let _ := Localization.AtPrime.algebraOfLiesOver (q.under R) q
  obtain ⟨π,hπ,u,hu⟩ := parameter_power q hq hF hc
  refine ⟨π,hπ,?_⟩
  intro t ht
  have he : Ideal.span {π ^ q.ramificationIdx R} = Ideal.span {algebraMap A B t} := by
    calc
      _ = (q.under R).map (algebraMap R B) := by
        rw [hc,Ideal.map_span,Set.image_singleton,hu,Ideal.span_singleton_mul_left_unit u.isUnit]
      _ = (maximalIdeal A).map (algebraMap A B) := by
        rw [← Localization.AtPrime.map_eq_maximalIdeal,Ideal.map_map,← IsScalarTower.algebraMap_eq]
      _ = _ := by rw [ht,Ideal.map_span,Set.image_singleton]
  obtain ⟨w,hw⟩ := Ideal.span_singleton_eq_span_singleton.mp he
  exact ⟨w,hw.symm.trans (mul_comm _ _)⟩

/-- At a contracted divisor, two parameters vanishing on its image
pull back to multiples of the same uniformizer. Their differential
rows are proportional modulo that uniformizer. -/
theorem contracted_factor {k B : Type} [CommRing k] [CommRing B] [Algebra k B]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (δ : ι → Derivation k B B) (x : ι → B) {i j : ι} (hij : i ≠ j)
    (π : B) (hi : π ∣ x i) (hj : π ∣ x j) :
    π ∣ (Matrix.of fun b t => δ t (x b)).det := by
  obtain ⟨u,hu⟩ := hi
  obtain ⟨w,hw⟩ := hj
  let A := Matrix.of fun b t => δ t (x b)
  let d := fun z t => δ t z
  have h₁ : A i = π • d u + u • d π := by
    funext t
    change δ t (x i) = π • δ t u + u • δ t π
    rw [hu,Derivation.leibniz]
  have h₂ : (A.updateRow i (d π)) j = π • d w + w • d π := by
    rw [Matrix.updateRow_ne hij.symm]
    funext t
    change δ t (x j) = π • δ t w + w • δ t π
    rw [hw,Derivation.leibniz]
  have haux : π ∣ (A.updateRow i (d π)).det := by
    let C := A.updateRow i (d π)
    have hz : (C.updateRow j (d π)).det = 0 := by
      have hC : C i = d π := Matrix.updateRow_self
      rw [← hC,Matrix.det_updateRow_eq_zero hij]
    change π ∣ C.det
    conv_rhs => rw [← Matrix.updateRow_eq_self C j]
    change C j = _ at h₂
    rw [h₂,Matrix.det_updateRow_add,Matrix.det_updateRow_smul,Matrix.det_updateRow_smul,
      hz,mul_zero,add_zero]
    exact dvd_mul_right _ _
  change π ∣ A.det
  conv_rhs => rw [← Matrix.updateRow_eq_self A i]
  rw [h₁,Matrix.det_updateRow_add,Matrix.det_updateRow_smul,Matrix.det_updateRow_smul]
  exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_right haux _)

/-- A local chart adapted to a center of codimension at least two
contains at least two generators of its maximal ideal. The preceding
calculation then gives positive order in the divisor stalk. -/
theorem contracted_jacobian {k A B : Type} [CommRing k] [CommRing A] [CommRing B]
    [IsLocalRing A] [IsNoetherianRing A] [IsDomain B] [IsDiscreteValuationRing B]
    [Algebra k B] (f : A →+* B) [IsLocalHom f] (hc : 1 < (maximalIdeal A).height)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (δ : ι → Derivation k B B) (x : ι → A) (s : Finset ι)
    (hs : maximalIdeal A = Ideal.span (x '' (s : Set ι))) :
    1 ≤ IsDiscreteValuationRing.addVal B (Matrix.of fun b t => δ t (f (x b))).det := by
  classical
  have hcard : (maximalIdeal A).height ≤ (s.image x).card := by
    apply Ideal.height_le_card_of_mem_minimalPrimes_span_finset
    rw [Finset.coe_image,← hs]
    exact ⟨⟨inferInstance,le_rfl⟩,fun _ h _ => h.2⟩
  have hgt : 1 < (s.image x).card := by exact_mod_cast lt_of_lt_of_le hc hcard
  obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp (lt_of_lt_of_le hgt Finset.card_image_le)
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible B
  have hd (b : ι) (hb : b ∈ s) : π ∣ f (x b) := by
    rw [← Ideal.mem_span_singleton,← hπ.maximalIdeal_eq]
    apply map_nonunit f
    rw [hs]
    exact Ideal.subset_span ⟨b,hb,rfl⟩
  rw [← IsDiscreteValuationRing.addVal_uniformizer hπ, IsDiscreteValuationRing.addVal_le_iff_dvd]
  exact contracted_factor δ (f ∘ x) hij π (hd i hi) (hd j hj)

end Parameters
end RPH.Series
