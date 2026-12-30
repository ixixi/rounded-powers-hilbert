module

public import RPH.ModelHeightLinear
public import RPH.ModelHeightMonomials
public import Mathlib.RingTheory.Localization.Integer

@[expose] public section


/-! Clearing the coefficients of the homogeneous polynomial by one
constant produces an actual section of a generated arithmetic line. -/
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField OAI.NumberTheory.Vojta MvPolynomial
open scoped Classical nonZeroDivisors
namespace RPH.ModelHeight
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
variable {Y : Scheme.{0}} {R K E Ω α I : Type} [CommRing R] [Field K] [NumberField K]
    [Field E] [Field Ω] [Fintype α] [Algebra K E]

theorem clear_coefficients (f : I → K) (S : Finset I) :
    ∃ (c : K) (_ : c ≠ 0) (a : I → 𝓞 K),
      ∀ i ∈ S, algebraMap (𝓞 K) K (a i) = c * f i := by
  obtain ⟨q,h⟩ := IsLocalization.exist_integer_multiples (𝓞 K)⁰ S f
  choose! a ha using h
  refine ⟨_,(map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).mpr
    (nonZeroDivisors.ne_zero q.property),a,?_⟩
  intro i hi
  exact (ha i hi).trans (Algebra.smul_def _ _)

namespace Family
variable {i : sp R ⟶ Y} {ι : R →+* Ω} {F : Family i ι} {κ : E →+* Ω}
    (setup : Setup) (p : Y ⟶ sp (𝓞 K)) (hF : F.Over κ)
    (hπ : (spMap ι ≫ i) ≫ p = spMap ((κ.comp (algebraMap K E)).comp (algebraMap (𝓞 K) K)))
    {x : α → E} (hx : ∀ j, F.Has (κ (x j)))

include setup hF hπ hx in
theorem polynomial (b : BaseForm K x) :
    ∃ (G : Family i ι) (_ : G.Over κ) (c : K) (_ : c ≠ 0) (s : Γ(G.H,⊤)),
      Ratio (spMap ι ≫ i) (G.s G.k) s (κ (algebraMap K E c * aeval x b.P)) := by
  obtain ⟨G,hG,h⟩ := monomials setup hF _ hx b.N Finset.univ
  obtain ⟨c,hc,a,ha⟩ := clear_coefficients b.P.coeff b.P.support
  let g := (κ.comp (algebraMap K E)).comp (algebraMap (𝓞 K) K)
  let w := fun d : α →₀ ℕ => ∏ j, κ (x j) ^ d j
  have hm (d) (hd : d ∈ b.P.support) :
      ∃ s : Γ(G.H,⊤), Ratio (spMap ι ≫ i) (G.s G.k) s (w d) := by
    obtain ⟨j,hj⟩ := h d (fun j => (le_degreeOf_of_mem_support j hd).trans
      ((degreeOf_le_totalDegree b.P j).trans b.bound))
    exact ⟨G.s j,by rw [show w d = G.w j from hj.symm]; exact G.ratio j⟩
  obtain ⟨s,hs⟩ := integral_sum p g hπ a w b.P.support hm
  refine ⟨G,hG,c,hc,s,?_⟩
  have he : (∑ d ∈ b.P.support, g (a d) * w d) =
      κ (algebraMap K E c * aeval x b.P) := by
    simp only [aeval_def,eval₂_eq',map_mul,map_sum,map_prod,map_pow,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d hd
    simp only [g,RingHom.comp_apply,ha d hd,map_mul,w,mul_assoc]
  rw [← he]
  exact hs

end Family
end RPH.ModelHeight
