module

public import RPH.OrderedGeometricVieta
public import RPH.OrderedGeometricTorus

@[expose] public section


/-! The equations of the lifted ordered points are the equations of
the Laurent morphism after the indicated rescaling. -/
noncomputable section
open Polynomial
namespace RPH.Ordered.Geometric
open FreeClosure Family
variable {s m N : ℕ} {B : Type} [CommRing B] {l : ℂˣ}

def root (b : Bool) (N : ℕ) (z : B) :=
  if b then z^N + Ring.inverse (z^N) else z^N

theorem scaled_image {R : Type} [CommRing R] [Algebra ℂ R] (hl : l^N = -1) (f : R →+* B) (a : Rˣ) (b : Bool) :
    root b N (f (cunit _ l * a).val) = -f (project b N a) := by
  have e : f (cunit _ l * a).val ^ N = -f (a^N).val := by
    rw [← map_pow,← Units.val_pow_eq_pow_val,mul_pow,← map_pow,hl,Units.val_mul,cunit_val,Units.val_neg,Units.val_one,map_neg,map_one,
      neg_one_mul,_root_.map_neg]
  cases b
  · exact e
  unfold root
  rw [ite_eq_left rfl,e]
  have h : Ring.inverse (-f (a^N).val) = -f ((a^N)⁻¹).val := by
    apply ((a^N).isUnit.map f).neg.mul_left_cancel
    rw [Ring.mul_inverse_cancel _ ((a^N).isUnit.map f).neg,neg_mul_neg,← map_mul,Units.mul_inv,map_one]
  rw [h]
  simp only [project,side,ite_true,map_add,neg_add]

theorem root_factor {I : Type} [Fintype I] {v : I → (A s)ˣ}
    {a : Params s ℂ →+* A s} {p : (Params s ℂ)[X]} {b : Bool}
    (hl : l^N = -1) (h : p.map a = ∏ i, (X + C (project b N (v i)))) (f : A s →+* B)
    (e : Fin m ≃ I) :
    Orders p m (f.comp a) (root b N ∘ f ∘ scaled l v ∘ e) := by
  unfold Orders
  rw [← map_map,h,Polynomial.map_prod,← Equiv.prod_comp e]
  apply Finset.prod_congr rfl
  intro i _
  simp only [Function.comp_apply,scaled,scaled_image hl,Polynomial.map_add,map_X,map_C,
    map_neg,sub_neg_eq_add]

theorem present {a : Params s ℂ →+* A s} {p : (Params s ℂ)[X]} {b : Bool}
    {y : Fin m → A s} {F : Rule (Params s ℂ) m}
    (hp : ∀ i : Fin s, ∃ n, p.coeff n = MvPolynomial.X i)
    (hf : ∀ (B : Type) [CommRing B] (f : A s →+* B), F (f.comp a) (f ∘ y))
    (ho : ∀ (B : Type) [CommRing B] (φ : Params s ℂ →+* B) z, F φ z →
      Orders p m φ (root b N ∘ z))
    (hu : ∀ (B : Type) [CommRing B] (φ : Params s ℂ →+* B) z, F φ z → (∀ i, IsUnit (z i)) →
      ∃! f : A s →+* B, f.comp (algebraMap ℂ _) = φ.comp MvPolynomial.C ∧ f ∘ y = z)
    (ha : a.comp MvPolynomial.C = algebraMap ℂ _) : Presented a F y := by
  refine ⟨fun f => hf _ f,?_⟩
  intro B _ φ z hz hn
  obtain ⟨f,⟨h1,h2⟩,h3⟩ := hu B φ z hz hn
  refine ⟨f,⟨?_,h2⟩,?_⟩
  · apply coeff_ext hp
    · rw [RingHom.comp_assoc,ha,h1]
    have h := ho B _ _ (hf B f)
    rw [h2] at h
    exact h.trans (ho B φ z hz).symm
  rintro g ⟨hg,hg'⟩
  exact h3 g ⟨by rw [← ha,← RingHom.comp_assoc,hg],hg'⟩

end RPH.Ordered.Geometric
