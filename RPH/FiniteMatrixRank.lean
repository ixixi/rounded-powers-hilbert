module

public import RPH.FiniteMatrixBoxes

@[expose] public section


/-! Column spaces of the cleared matrices. A vector of entries is represented
by the Laurent polynomial with those coefficients, including all zero rows. -/
noncomputable section
open RPH.Laurent RPH.Box Module AddMonoidAlgebra
open scoped Classical

namespace RPH.FiniteMatrix

local instance : Fact (Nat.Prime 101) := ⟨by decide⟩

variable (B a : ℕ) (v : Fin 3) (S : Finset X)

/-- Keep every column on the left and the columns indexed by S on the right. -/
def column : (↥(V B) ⊕ ↥S) → R :=
  Sum.elim (fun h => single h.val 1 * F v ^ a) (fun h => single h.val 1 * A a)

theorem left_shift (h : ↥(V B)) (x : X) :
    (column B a v S (.inl h)).coeff (h.val + x) = (F v ^ a).coeff x := by
  simp only [column,Sum.elim_inl,coeff_single_mul_add,one_mul]

theorem left_other (h : ↥(V B)) (y : X) (hy : ∀ x, h.val + x ≠ y) :
    (column B a v S (.inl h)).coeff y = 0 :=
  coeff_single_mul_of_forall_add_ne _ _ hy

theorem right_shift (h : ↥S) :
    column B a v S (.inr h) = single (h.val + ix (2*a) 0) 1 := by
  simp only [column,Sum.elim_inr,A,single_mul_single,one_mul]

def columns : Submodule K R := Submodule.span K (Set.range (column B a v S))

def combine : Space K (V B) × Space K S →ₗ[K] R where
  toFun x := x.1.val * F v ^ a + x.2.val * A a
  map_add' x y := by
    change (x.1.val+y.1.val) * _ + (x.2.val+y.2.val) * _ = _
    rw [add_mul,add_mul,add_add_add_comm]
  map_smul' c x := by
    change (c • x.1.val) * _ + (c • x.2.val) * _ = c • (_+_)
    rw [smul_mul_assoc,smul_mul_assoc,smul_add]

theorem columns_eq : columns B a v S = LinearMap.range (combine B a v S) := by
  let b := (Box.basis K (V B)).prod (Box.basis K S)
  have he : column B a v S = (combine B a v S) ∘ b := by
    funext i
    cases i <;>
      simp [column,combine,b,Basis.prod_apply,Box.basis_apply]
  rw [columns,he,Set.range_comp,← Submodule.map_span,b.span_eq,Submodule.map_top]

theorem A_ne : A a ≠ 0 := by
  intro h
  have e := A_inv a
  rw [h,zero_mul] at e
  exact zero_ne_one e

theorem relation (f g : R) :
    f * F v ^ a + g * A a = 0 ↔ ∃ u : R, f = -(u * A a) ∧ g = u * F v ^ a := by
  constructor
  · intro h
    let u := (-f) * single (ix (-(2*a)) 0) (1:K)
    have hu : f = -(u * A a) := by
      rw [show u = _ from rfl,mul_assoc,mul_comm _ (A a),A_inv,mul_one,neg_neg]
    refine ⟨u,hu,mul_right_cancel₀ (A_ne a) ?_⟩
    rw [hu,neg_mul,neg_add_eq_zero] at h
    rw [← h,mul_right_comm]
  · rintro ⟨u,rfl,rfl⟩
    rw [neg_mul,mul_right_comm u,neg_add_cancel]

theorem restriction (u : R) :
    (u * A a).coeff.support ⊆ V B ∧ (u * F v ^ a).coeff.support ⊆ V B ↔
      u.coeff.support ⊆ W B a := by
  rw [W,← allowed_iff (pair v a) (maxima v a) (by decide) (by decide)]
  exact ⟨fun h b => by cases b; exact h.1; exact h.2,fun h => ⟨h false,h true⟩⟩

def relations : Space K (W B a) →ₗ[K] Space K (V B) × Space K (V B) where
  toFun u :=
    let h := (restriction B a v u.val).mpr u.property
    (-⟨u.val * A a,h.1⟩,⟨u.val * F v ^ a,h.2⟩)
  map_add' u z := by
    apply Prod.ext <;> apply Subtype.ext
    · change -((u.val+z.val)*A a) = -(u.val*A a) + -(z.val*A a)
      rw [add_mul,neg_add]
    · exact add_mul u.val z.val _
  map_smul' c u := by
    apply Prod.ext <;> apply Subtype.ext
    · change -((c • u.val)*A a) = c • -(u.val*A a)
      rw [smul_mul_assoc,smul_neg]
    · exact smul_mul_assoc c u.val _

theorem relations_injective : Function.Injective (relations B a v) := by
  intro u z e
  have h : -(u.val * A a) = -(z.val * A a) :=
    congrArg (fun x : Space K (V B) × Space K (V B) => x.1.val) e
  exact Subtype.ext (mul_right_cancel₀ (A_ne a) (neg_injective h))

theorem kernel : LinearMap.ker (combine B a v (V B)) = LinearMap.range (relations B a v) := by
  ext x
  rw [LinearMap.mem_ker]
  change x.1.val * F v ^ a + x.2.val * A a = 0 ↔ _
  rw [relation]
  constructor
  · rintro ⟨u,hf,hg⟩
    have h : u.coeff.support ⊆ W B a := by
      apply (restriction B a v u).mp
      rw [← hg,show u * A a = -x.1.val by rw [hf,neg_neg]]
      exact ⟨(-x.1).property,x.2.property⟩
    exact ⟨⟨u,h⟩,Prod.ext (Subtype.ext hf.symm) (Subtype.ext hg.symm)⟩
  · rintro ⟨u,rfl⟩
    exact ⟨u.val,rfl,rfl⟩

theorem full_rank : finrank K (columns B a v (V B)) = 2*(B+1)^2 - (B+1-a)^2 := by
  have h := LinearMap.finrank_range_add_finrank_ker (combine B a v (V B))
  rw [kernel,LinearMap.finrank_range_of_inj (relations_injective B a v),
    Module.finrank_prod,dimension,dimension,card_V,card_W] at h
  rw [columns_eq]
  omega

end RPH.FiniteMatrix
