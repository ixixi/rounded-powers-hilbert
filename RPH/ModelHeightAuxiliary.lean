module

public import RPH.ModelHeightForms
public import RPH.ModelHeightGenerated

@[expose] public section


/-! Realize the product of the chosen homogeneous equations of vertical
poles as a section of one tensor power of the generated base line. -/
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField OAI.NumberTheory.Vojta MvPolynomial
open RPH.Projection RPH.Laurent RPH.Series
open scoped Classical
namespace RPH.ModelHeight
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Cover.ring Cover.alg Cover.ft Cover.dom Cover.integral
attribute [local instance] Cover.op Cover.sm Cover.proper

variable {α K E Ω : Type} [Field K] [Field E] [Field Ω] [Fintype α]
namespace BaseForm
variable [Algebra K E] {x : α → E}

def aggregate (T : Finset (BaseForm K x)) (m : ℕ) : BaseForm K x where
  P := (∏ b ∈ T, b.P) ^ m
  N := (∑ b ∈ T, b.N) * m
  bound := by
    rw [mul_comm]
    exact (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ ((totalDegree_finsetProd _ _).trans
      (Finset.sum_le_sum fun b _ => b.bound)))
  nz := by
    rw [map_pow,map_prod]
    exact pow_ne_zero m (Finset.prod_ne_zero_iff.mpr fun b _ => b.nz)

theorem aggregate_eq {C : Type} [CommRing C] [Algebra C Ω] [IsFractionRing C Ω]
    [Algebra E Ω] (g : K →+* C) (u v : α → C)
    (hg : ∀ c, algebraMap C Ω (g c) = algebraMap E Ω (algebraMap K E c))
    (hu : ∀ i, algebraMap C Ω (u i) = algebraMap C Ω (v i) * algebraMap E Ω (x i))
    (T : Finset (BaseForm K x)) (m : ℕ) :
    localValue g u v (aggregate T m) = (∏ b ∈ T, localValue g u v b) ^ m := by
  apply IsFractionRing.injective C Ω
  simp only [localValue,map_pow,map_prod,evaluate g u v hg hu _ _ (BaseForm.bound _)]
  simp only [aggregate,map_pow,map_prod,Finset.prod_mul_distrib,mul_pow,Finset.prod_pow_eq_pow_sum,
    pow_mul]
end BaseForm

namespace Cover
variable [NumberField K] {k p l c : ℕ} {a : ℕ → Fin k → ℝ} {f : LocalFrame a K}
    {P : Split (f.W c) p l} [Algebra (RingOf E f.s l) Ω] {ρ : K →+* E} {η : Ω}
local notation "κ₀" => RingHom.comp (algebraMap (RingOf E f.s l) Ω)
  (algebraMap E (RingOf E f.s l))
variable (V : Cover f P ρ η) (setup : Setup) (A : Pencil)

include setup A in
set_option maxHeartbeats 1000000 in
theorem auxiliary_sections (x : α → E)
    (hw : V.extendsOn (Finset.univ.image (fun i => κ₀ (x i)))) :
    let _ := ρ.toAlgebra
    ∃ (H : V.X.Modules) (_ : IsLine H) (d : Metric V.π H),
      IntegralGenerators V.i V.hi V.ι d κ₀ ∧
      ∀ n : ℕ, ∃ c : Fibre.LocalEval (presheaf (tensorPow H n)) (Fibre.evalAt V.fieldPoint),
        ∀ b : BaseForm K x, b.N = n →
          ∃ s : Γ(tensorPow H n,⊤), c.eval ⊤ trivial s = κ₀ (aeval x b.P) := by
  intro _
  let _ := (RingHom.comp κ₀ ρ).toAlgebra
  let e : E →ₐ[K] Ω := { κ₀ with commutes' := fun _ => rfl }
  let w := fun i => κ₀ (x i)
  have he : ∀ z ∈ Finset.univ.image w, ∃ c : E, κ₀ c = z := by
    intro z hz
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hz
    exact ⟨x j,rfl⟩
  obtain ⟨H,hH,d,hi,t,ht,hr⟩ := V.base_model setup A _ hw he
  have hy : V.fieldPoint ≫ V.π = spMap (algebraMap K Ω) := by
    rw [fieldPoint, Category.assoc,V.hi,spMap,spMap,← Spec.map_comp,← CommRingCat.ofHom_comp,
      show V.ι.comp (algebraMap K V.R) = algebraMap K Ω from RingHom.ext V.hc]
  let B := Fibre.normalized V.fieldPoint d.b t
  have h₀ : Fibre.Product B 1 1 := by
    have h : B.eval ⊤ trivial t = 1 :=
      (Fibre.normalized_eval V.fieldPoint d.b t t).trans (div_self ht)
    exact h ▸ Fibre.Product.single (b := B) t
  have hs (i) : Fibre.Product B 1 (w i) := by
    obtain ⟨s,h⟩ := hr (w i) (Finset.mem_image_of_mem w (Finset.mem_univ i))
    have h' : B.eval ⊤ trivial s = w i := (Fibre.normalized_eval V.fieldPoint d.b t s).trans h
    exact h' ▸ Fibre.Product.single (b := B) s
  refine ⟨H,hH,d,hi,?_⟩
  intro n
  obtain ⟨c,hc⟩ := Fibre.polynomials V.fieldPoint hy B hs h₀ n
  refine ⟨c,?_⟩
  rintro b rfl
  obtain ⟨s,hs⟩ := hc _ b.bound
  exact ⟨s,hs.trans (MvPolynomial.comp_aeval_apply x e b.P).symm⟩

end Cover
end RPH.ModelHeight
