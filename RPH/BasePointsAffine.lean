module

public import RPH.BasePointsCore
public import RPH.ModelHeightAffineLimit
public import RPH.ModelHeightBounds

@[expose] public section


/-! Simultaneous specialization on a prescribed target affine open.
All functions regular on that open have the prescribed germs. -/
noncomputable section
open Filter CategoryTheory AlgebraicGeometry NumberField OAI.NumberTheory.Vojta
open RPH.GenericGerms RPH.Parameters RPH.GenericIndependence RPH.ModelHeight.Fibre
open scoped Classical
namespace RPH.ModelHeight.Base
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Base.ring Base.alg Base.ft Base.dom Base.integral Base.op

variable {K E I : Type} [Field K] [NumberField K] [Field E] {ρ : K →+* E} {x : I → E}
    (B : Base ρ x) {φ : E →+* Sequences K} {b : ℕ → B.R →ₐ[K] K}
    {Y : Scheme.{0}} (g : B.X ⟶ Y)

omit [NumberField K] in
theorem affine_image (hb : B.Realizes φ b) {U : Y.Opens} (hU : IsAffineOpen U)
    (h : supp (B.fieldPoint ≫ g) ∈ U) :
    ∃ v : ℕ → Γ(Y,U) →+* K,
      (∀ᶠ n in atTop, ∃ hn : supp ((chartPoint B.i B.hi (b n)).val ≫ g) ∈ U,
        ∀ r, v n r = scalar (evalAt ((chartPoint B.i B.hi (b n)).val ≫ g)) U hn r) ∧
      ∀ r, emit K (fun n => v n r) = φ (scalar (evalAt (B.fieldPoint ≫ g)) U h r) := by
  have hh : supp (spMap B.ι ≫ B.i ≫ g) ∈ Set.range hU.fromSpec := by
    rw [hU.range_fromSpec,← Category.assoc]
    exact h
  obtain ⟨a,ha,p,hp⟩ := Bounded.near_point (B.i ≫ g) hU.fromSpec B.ι hh
  obtain ⟨e,q,he,hq,hem⟩ := B.local_points hb a ha
  have hf : spMap (e.comp p) ≫ hU.fromSpec = B.fieldPoint ≫ g := by
    rw [← Bounded.sp_comp,Category.assoc,hp,← Category.assoc,he,← Category.assoc]
  refine ⟨fun n => (q n).comp p,?_,?_⟩
  · filter_upwards [hq] with n hn
    have hv : spMap ((q n).comp p) ≫ hU.fromSpec = (chartPoint B.i B.hi (b n)).val ≫ g := by
      rw [← Bounded.sp_comp,Category.assoc,hp,← Category.assoc,hn,← Category.assoc]
      rfl
    have hw : supp ((chartPoint B.i B.hi (b n)).val ≫ g) ∈ U := by
      apply hU.range_fromSpec.le
      rw [← hv]
      exact Set.mem_range_self _
    exact ⟨hw,Bounded.affine_test U hU _ hw _ hv⟩
  · intro r
    exact (hem (p r)).trans (congrArg φ (Bounded.affine_test U hU _ h _ hf r))

/-- Projective height on the common affine chart. The entire tuple
is evaluated on one open, and it may have zero coordinates. -/
theorem affine_height {J : Type} [Fintype J] {m : ℕ → ℕ}
    (hb : B.Realizes φ b) (hs : SmallMap m φ)
    {U : Y.Opens} (hU : IsAffineOpen U) (h : supp (B.fieldPoint ≫ g) ∈ U)
    (r : J → Γ(Y,U)) :
    ∃ w : ℕ → J → K,
      (∀ j, emit K (fun n => w n j) = φ (scalar (evalAt (B.fieldPoint ≫ g)) U h (r j))) ∧
      (∀ᶠ n in atTop, ∃ hn : supp ((chartPoint B.i B.hi (b n)).val ≫ g) ∈ U,
        ∀ j, w n j = scalar (evalAt ((chartPoint B.i B.hi (b n)).val ≫ g)) U hn (r j)) ∧
      Sublinear m (fun n => Height.logHeight (w n)) := by
  obtain ⟨v,hv,he⟩ := B.affine_image g hb hU h
  refine ⟨fun n j => v n (r j),fun j => he (r j),?_,?_⟩
  · filter_upwards [hv] with n hn
    obtain ⟨hn,hv⟩ := hn
    exact ⟨hn,fun j => hv (r j)⟩
  · exact tuple_small hs _ fun j => ⟨_,(he (r j)).symm⟩

end RPH.ModelHeight.Base
