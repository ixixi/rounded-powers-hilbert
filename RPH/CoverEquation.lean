module

public import RPH.AffineCover

@[expose] public section


/-! A primitive equation gives an integral affine source of the right
generic degree. The discarded locus is just the zero locus of the
content of the original equation. -/
noncomputable section
open Polynomial Module
open scoped Classical
namespace RPH.Covers
variable {k : ℕ} {K : Type} [Field K]
local notation "R₀" => Params k K
local notation "T₀" => Functions k K

theorem closed (a : Params k K) (ha : a ≠ 0) :
    AffineThin K {z | value (K := K) z a = 0} := by
  refine .subset (.closed (Ideal.span {a}) (by simpa using ha)) ?_
  intro z hz x hx
  obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp hx
  rw [map_mul,show value z a = 0 from hz,zero_mul]

variable (F : Family k K)

def lift : AdjoinRoot F →+* AdjoinRoot (generic F) :=
  AdjoinRoot.lift ((AdjoinRoot.of (generic F)).comp (algebraMap R₀ T₀))
    (AdjoinRoot.root (generic F)) (by rw [← eval₂_map]; exact AdjoinRoot.eval₂_root _)

theorem lift_mk (G : Family k K) :
    lift F (AdjoinRoot.mk F G) = AdjoinRoot.mk (generic F) (generic G) := by
  rw [lift,AdjoinRoot.lift_mk,← eval₂_map]
  exact AdjoinRoot.aeval_eq _

theorem lift_injective (hp : F.IsPrimitive) : Function.Injective (lift F) := by
  intro x y h
  induction x using AdjoinRoot.induction_on with
  | ih p =>
    induction y using AdjoinRoot.induction_on with
    | ih q =>
      rw [lift_mk,lift_mk,AdjoinRoot.mk_eq_mk] at h
      rw [AdjoinRoot.mk_eq_mk]
      apply hp.dvd_of_fraction_map_dvd_fraction_map (K := T₀)
      rw [Polynomial.map_sub]
      exact h

theorem fraction (hp : F.IsPrimitive) (hi : Irreducible (generic F)) :
    let _ : Fact (Irreducible (generic F)) := ⟨hi⟩
    let _ := (lift F).toAlgebra
    IsFractionRing (AdjoinRoot F) (AdjoinRoot (generic F)) := by
  intro _ _
  have hinj := lift_injective F hp
  have : IsDomain (AdjoinRoot F) := Function.Injective.isDomain _ hinj
  apply (isLocalization_iff _ _).mpr
  refine ⟨fun y => isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ hinj).mpr
    (nonZeroDivisors.ne_zero y.property)),?_,fun h => ⟨1,congrArg (_ * ·) (hinj h)⟩⟩
  intro z
  induction z using AdjoinRoot.induction_on with
  | ih p =>
    obtain ⟨b,hb,he⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R₀) p
    have hn : AdjoinRoot.of F b ≠ 0 := by
      apply (map_ne_zero_iff _ hinj).mp
      rw [lift,AdjoinRoot.lift_of,RingHom.comp_apply]
      exact (_root_.map_ne_zero _).mpr ((map_ne_zero_iff _ (IsFractionRing.injective R₀ T₀)).mpr
        (nonZeroDivisors.ne_zero hb))
    refine ⟨⟨AdjoinRoot.mk F (IsLocalization.integerNormalization (nonZeroDivisors R₀) p),
      ⟨AdjoinRoot.of F b,mem_nonZeroDivisors_of_ne_zero hn⟩⟩,?_⟩
    change _ * lift F (AdjoinRoot.of F b) = lift F (AdjoinRoot.mk F _)
    have he' : generic (IsLocalization.integerNormalization (nonZeroDivisors R₀) p) =
        C (algebraMap R₀ T₀ b) * p := by rw [generic,he,← smul_eq_C_mul,algebraMap_smul]
    rw [lift_mk,he',map_mul]
    rw [lift,AdjoinRoot.lift_of,RingHom.comp_apply]
    exact mul_comm _ _

theorem primitive (hp : F.IsPrimitive) (hi : Irreducible (generic F)) (hd : 2 ≤ F.natDegree) :
    AffineThin K {z | ∃ y : K, (specialize F z).IsRoot y} := by
  let _ : Fact (Irreducible (generic F)) := ⟨hi⟩
  let _ := (lift F).toAlgebra
  have : IsDomain (AdjoinRoot F) := Function.Injective.isDomain _ (lift_injective F hp)
  have := fraction F hp hi
  have : FiniteDimensional T₀ (AdjoinRoot (generic F)) :=
    Module.Finite.of_basis (AdjoinRoot.powerBasis hi.ne_zero).basis
  refine .subset (.image (AdjoinRoot F) (AdjoinRoot (generic F)) ?_ ?_) ?_
  · exact AdjoinRoot.lift_comp_of (f := F) (by rw [← eval₂_map]; exact AdjoinRoot.eval₂_root _)
  · rw [(AdjoinRoot.powerBasis hi.ne_zero).finrank,AdjoinRoot.powerBasis_dim,generic_degree]
    exact hd
  · rintro z ⟨y,hy⟩
    have he : eval₂ (value z) y F = 0 := by rw [← eval_map]; exact hy
    exact ⟨AdjoinRoot.lift (value z) y he,AdjoinRoot.lift_comp_of he⟩

theorem root_locus (hi : Irreducible (generic F)) (hd : 2 ≤ F.natDegree) :
    AffineThin K {z | ∃ y : K, (specialize F z).IsRoot y} := by
  let _ : NormalizedGCDMonoid R₀ := Classical.choice inferInstance
  have hn : F.content ≠ 0 := by
    rw [Ne,content_eq_zero_iff]
    intro he
    simp [he] at hd
  have hne : algebraMap R₀ T₀ F.content ≠ 0 := (map_ne_zero_iff _
    (IsFractionRing.injective R₀ T₀)).mpr hn
  have hp : Irreducible (generic F.primPart) := by
    have e := congrArg (generic (K:=K)) F.eq_C_content_mul_primPart
    rw [show generic F = C (algebraMap R₀ T₀ F.content) * generic F.primPart by
      simpa only [generic,Polynomial.map_mul,map_C] using e] at hi
    exact ((irreducible_mul_iff.mp hi).resolve_left
      (fun h => h.1.not_isUnit (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hne)))).1
  refine .subset (.union (closed _ hn) (primitive _ F.isPrimitive_primPart hp
    (by rwa [natDegree_primPart]))) ?_
  rintro z ⟨y,hy⟩
  change eval y (F.map (value z)) = 0 at hy
  rw [F.eq_C_content_mul_primPart,Polynomial.map_mul,map_C,eval_mul,eval_C,mul_eq_zero] at hy
  exact hy.imp id (fun h => ⟨y,h⟩)

theorem iff_poly {S : Set (Fin k → ℤ)} : AffineThin K S ↔ PolyThin K S := by
  refine ⟨to_poly,fun h => ?_⟩
  induction h with
  | closed a ha => exact closed a ha
  | cover F hi hd => exact root_locus F hi hd
  | union _ _ h h' => exact .union h h'
  | subset _ h ih => exact .subset ih h

end RPH.Covers
