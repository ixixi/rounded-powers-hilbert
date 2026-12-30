module

public import RPH.RegularProjection
public import RPH.RootGeometry

@[expose] public section


/-! The target field is C(Z)(t). Separate the countability needed for
the change of constants from the two substitutions. -/
noncomputable section
open IntermediateField RPH.Constants RPH.Series RPH.Projection RPH.GenericLaurent
open scoped Classical
namespace RPH.RegularConstants
variable {k s p l c d : ℕ} {a : ℕ → Fin k → ℝ}
  {K E F B A : Type} [Field K] [NumberField K] [Field E] [Field F] [Field B] [Field A]

theorem closure_countable (D : Type) [Field D] [Countable D] : Countable (AlgebraicClosure D) := by
  let _ : Countable (Polynomial D) := Polynomial.toFinsupp_injective.countable
  let C := AlgebraicClosure D
  let V := Σ P : Polynomial D, ↥(P.aroots C).toFinset
  let f : V → C := fun a => a.2
  apply Function.Surjective.countable (f := f)
  intro x
  have h : x ∈ ((minpoly D x).aroots C).toFinset :=
    Multiset.mem_toFinset.mpr (Polynomial.mem_aroots.mpr
      ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral x),minpoly.aeval D x⟩)
  exact ⟨⟨_,x,h⟩,rfl⟩

theorem functions_countable (l : ℕ) (F : Type) [Field F] [Countable F] :
    Countable (Functions l F) := by
  let A := Params l F
  let _ : Countable A := Function.Injective.countable
    (f := fun p : Params l F => AddMonoidAlgebra.coeff p)
    (fun _ _ h => MvPolynomial.ext _ _ (fun i => DFunLike.congr_fun h i))
  let q (b : A × A) : FractionRing A := algebraMap A _ b.1 / algebraMap A _ b.2
  apply Function.Surjective.countable (f := q)
  intro x
  obtain ⟨p,r,_,he⟩ := IsFractionRing.div_surjective A x
  exact ⟨(p,r),he⟩

theorem closed_entry [Algebra B A] [Algebra F A] {Y : Fin d → A} {X : Fin k → A}
    (h : AlgebraicIndependent F X)
    (hxy : ∀ x : A, x ∈ adjoin B (Set.range Y) ↔ x ∈ adjoin F (Set.range X))
    (hy : ∀ x : A, IsAlgebraic (adjoin B (Set.range Y)) x → x ∈ adjoin B (Set.range Y)) :
    ClosedImage (entry h) := by
  let _ := (entry h).toAlgebra
  let T := adjoin B (Set.range Y)
  let g : Functions k F →+* T := (entry h).codRestrict T (fun u =>
    (hxy _).mpr ((entry_range h _).mp ⟨u,rfl⟩))
  intro x hx
  exact (entry_range h _).mpr ((hxy x).mp (hy x
    (hx.ringHom_of_comp_eq g (RingHom.id A) g.injective rfl)))

theorem powered_projected (f : LocalFrame a K) (P : Split (f.W c) p l) (ρ : K →+* E)
    (j : E →+* F) (N : ℕ)
    (θ : TorusField E f.s l →+* Ambient F f.s l) (hθ : Powered j N θ) (i : Fin p) :
    θ (torusIn (GenericBack.projected f P ρ i)) =
      Image.overFieldAt f P.π c N ((algebraMap F (Functions l F)).comp (j.comp ρ)) i := by
  have hc := hθ.1
  have ht := hθ.2.1
  unfold torusIn at *
  simp only [GenericBack.projected,map_sum,map_mul,hc,ht,Image.overFieldAt,
    Image.coordinatesAt,Image.laurent_generic,RingHom.comp_apply,pol]

theorem powered_coordinates (f : LocalFrame a K) (P : Split (f.W c) p l) (ρ : K →+* E)
    (b : Fin p → E) (j : E →+* F) (N : ℕ)
    (θ : TorusField E f.s l →+* Ambient F f.s l) (hθ : Powered j N θ) (i : Fin k) :
    let B := Functions l F
    let A := Ambient F f.s l
    let Y := Image.overFieldAt f P.π c N ((algebraMap F B).comp (j.comp ρ))
    θ (torusIn (GenericBack.coordinates f P ρ b i)) =
      GenericBack.recover P ((algebraMap B A).comp ((algebraMap F B).comp (j.comp ρ)))
        (fun u => Y u + algebraMap B A (algebraMap F B (j (b u))))
        (fun u => algebraMap B A (pol (MvPolynomial.X u))) i := by
  intro B A Y
  have hc := hθ.1
  have hz := hθ.2.2
  have ht := powered_projected f P ρ j N θ hθ
  unfold torusIn at *
  simp only [GenericBack.coordinates,GenericBack.recover,map_sum,map_mul,map_add,
    RingHom.comp_apply,hc,hz,ht]
  rfl

end RPH.RegularConstants
