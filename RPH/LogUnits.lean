module

public import RPH.LogLocal

@[expose] public section


/-! Equality up to an actual local unit in the function field. -/
noncomputable section
open Module KaehlerDifferential
namespace RPH.LogForm
variable {C K L ι α : Type} [CommRing C] [Field K] [Field L] [Algebra K L]
    (g : C →+* L)

def Related (x y : L) : Prop := ∃ u : Cˣ, x = y * g u

theorem same (x : L) : Related g x x := ⟨1,by simp⟩

variable {g} {x y z w : L}

theorem related_symm (h : Related g x y) : Related g y x := by
  obtain ⟨u,rfl⟩ := h
  exact ⟨u⁻¹,by rw [mul_assoc,← map_mul,Units.mul_inv,map_one,mul_one]⟩

theorem related_trans (h : Related g x y) (k : Related g y z) : Related g x z := by
  obtain ⟨u,rfl⟩ := h
  obtain ⟨v,rfl⟩ := k
  exact ⟨v*u,by rw [Units.val_mul,map_mul,mul_assoc]⟩

theorem related_mul (h : Related g x y) (k : Related g z w) : Related g (x*z) (y*w) := by
  obtain ⟨u,rfl⟩ := h
  obtain ⟨v,rfl⟩ := k
  exact ⟨u*v,by rw [Units.val_mul,map_mul]; ring⟩

theorem related_prod [Fintype ι] {x y : ι → L} (h : ∀ i, Related g (x i) (y i)) :
    Related g (∏ i, x i) (∏ i, y i) := by
  choose u hu using h
  exact ⟨∏ i, u i,by simp only [hu,Finset.prod_mul_distrib,Units.coe_prod,map_prod]⟩

theorem related_unit (hi : Function.Injective g)
    (h : x ∈ g.range) (h' : y ∈ g.range) (he : x*y = 1) : Related g x 1 := by
  obtain ⟨r,rfl⟩ := h
  obtain ⟨s,rfl⟩ := h'
  have h : r*s = 1 := hi (by rw [map_mul,he,map_one])
  exact ⟨⟨r,s,h,(mul_comm ..).trans h⟩,(one_mul _).symm⟩

theorem related_span [IsDomain C] {x y : C} (h : Ideal.span {x} = Ideal.span {y}) :
    Related g (g x) (g y) := by
  obtain ⟨u,hu⟩ := Ideal.span_singleton_eq_span_singleton.mp h.symm
  exact ⟨u,by rw [← map_mul,hu]⟩

variable [Fintype ι] [DecidableEq ι] (hi : Function.Injective g)
include hi

theorem determinant_unit {M : Type} [AddCommGroup M] [Module L M]
    (b c : Basis ι L M) (h : ∀ i j, b.repr (c i) j ∈ g.range)
    (h' : ∀ i j, c.repr (b i) j ∈ g.range) (v : ι → M) :
    Related g (b.toMatrix v).det (c.toMatrix v).det := by
  have he : (b.toMatrix c).det * (c.toMatrix b).det = 1 := by
    rw [← Matrix.det_mul,Basis.toMatrix_mul_toMatrix_flip,Matrix.det_one]
  have hr : Related g (b.toMatrix c).det 1 :=
    related_unit hi (regular_det _ _ (fun i j => h j i))
      (regular_det _ _ (fun i j => h' j i)) he
  have H := related_mul hr (same g (c.toMatrix v).det)
  rwa [← Matrix.det_mul,Basis.toMatrix_mul_toMatrix,one_mul] at H

end RPH.LogForm
