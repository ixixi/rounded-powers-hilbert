module

public import RPH.ModelHeightAvoid
public import RPH.ModelHeightUnit

@[expose] public section


/-! The reduction of a rational point avoids the discarded arithmetic
fibres at every place outside a fixed finite set. -/
noncomputable section
open NumberField AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
open scoped Classical
namespace RPH.ModelHeight
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
variable {K : Type} [Field K] [NumberField K] {X : Scheme.{0}} {π : X ⟶ sp K}

theorem integral_completion (v : FinitePlace K) (a : K) (h : v a ≤ 1) :
    algebraMap K (Kv v.maximalIdeal) a ∈ Ov v.maximalIdeal := by
  let w := v.maximalIdeal
  change valV w (algebraMap K (Kv w) a) ≤ 1
  have hw : w.valuation K a ≤ 1 := by
    by_contra! hn
    have ht := WithZeroMulInt.toNNReal_strictMono
      (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w) hn
    apply h.not_gt
    rw [← FinitePlace.mk_maximalIdeal v,FinitePlace.mk_apply,FinitePlace.norm_embedding']
    simpa using ht
  rw [← w.valuedAdicCompletion_eq_valuation'] at hw
  exact hw

namespace Arithmetic
variable (M : Arithmetic π)

def Extends (x : Pt π K) (v : FinitePlace K) (y : sp (Ov v.maximalIdeal) ⟶ M.Y) : Prop :=
  spMap (Ov v.maximalIdeal).subtype ≫ y =
    spMap (algebraMap K (Kv v.maximalIdeal)) ≫ x.val ≫ M.j

theorem centre (x : Pt π K) (v : FinitePlace K) (y : sp (Ov v.maximalIdeal) ⟶ M.Y)
    (hy : M.Extends x v y) (c : 𝓞 K) (hc : v (algebraMap (𝓞 K) K c) = 1) :
    c ∉ (show PrimeSpectrum (𝓞 K) from M.base (supp y)).asIdeal := by
  let w := v.maximalIdeal
  let g := algebraMap K (Kv w)
  let a := algebraMap (𝓞 K) K
  obtain ⟨φ,hφ⟩ := Spec.map_surjective (y ≫ M.base)
  have he : spMap (Ov w).subtype ≫ Spec.map φ = spMap g ≫ spMap a := by
    rw [hφ,← Category.assoc,hy,Category.assoc,Category.assoc,M.genericFibre.w,
      ← Category.assoc x.val,x.property]
    change spMap g ≫ spMap (algebraMap K K) ≫ spMap a = _
    rw [show spMap (algebraMap K K) = 𝟙 _ from Spec.map_id _,Category.id_comp]
  unfold spMap at he
  rw [← Spec.map_comp,← Spec.map_comp] at he
  have he' : (φ c : Kv w) = g (a c) :=
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective he)) c
  have hu : IsUnit (φ c : Ov w) := by
    have hi := integral_completion v ((a c)⁻¹) (by rw [map_inv₀]; exact (congrArg Inv.inv hc).le.trans (by simp))
    let b : Ov w := ⟨g ((a c)⁻¹),hi⟩
    have hn : a c ≠ 0 := by
      intro h
      change v (a c) = 1 at hc
      simp [h] at hc
    have heq : (φ c : Ov w) * b = 1 := by
      apply Subtype.ext
      change (φ c : Kv w) * g ((a c)⁻¹) = 1
      rw [he',← map_mul,mul_inv_cancel₀ hn,map_one]
    exact ⟨⟨_,b,heq,(mul_comm _ _).trans heq⟩,rfl⟩
  change c ∉ (show PrimeSpectrum (𝓞 K) from supp (y ≫ M.base)).asIdeal
  rw [← hφ]
  exact fun h => h hu

theorem good_centres (U W : Set M.Y) (hU : IsOpen U) (hW : IsOpen W)
    (h : ∀ x : X, M.j x ∈ U → M.j x ∈ W) :
    ∃ S : Finset (FinitePlace K), ∀ v ∉ S, ∀ (x : Pt π K) (y : sp (Ov v.maximalIdeal) ⟶ M.Y),
      M.Extends x v y → supp y ∈ U → supp y ∈ W := by
  obtain ⟨c,hc,h⟩ := M.avoid U W hU hW h
  have hn : algebraMap (𝓞 K) K c ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).mpr hc
  obtain ⟨S,hS⟩ := Moving.units_off_finite (x := fun _ : Unit => algebraMap (𝓞 K) K c) (fun _ => hn)
  exact ⟨S,fun v hv x y hy hU => h _ hU (M.centre x v y hy c (hS v hv ()))⟩

end Arithmetic
end RPH.ModelHeight
