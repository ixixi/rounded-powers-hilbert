module

public import RPH.OrderedSmallFieldOpen

@[expose] public section


/-! The represented cover pulls back with its distinguished coordinates.
Connectedness and integrality descend from the complex scalar extension. -/
noncomputable section
namespace RPH.Ordered.SmallField
open Geometric Family
open scoped TensorProduct
variable {K S D E A B : Type} [Field K] [Field S] [CommRing D] [CommRing E] [CommRing A]
  [CommRing B] {m : ℕ}

theorem square_injective {i : K →+* A} {σ : K →+* S} {u : A →+* B} {v : S →+* B}
    (h : Square i σ u v) : Function.Injective u := by
  let _ := i.toAlgebra
  let _ := σ.toAlgebra
  let w := Algebra.TensorProduct.includeRight (R := K) (A := A) (B := S)
  obtain ⟨g,hg,_⟩ := h.lift (algebraMap A (A ⊗[K] S)) w.toRingHom (tensor K A S).comm
  have hi : Function.Injective (g.comp u) := by
    rw [hg]
    exact Algebra.TensorProduct.includeLeft_injective (S := A) σ.injective
  exact Function.Injective.of_comp hi

theorem connected_descent {u : A →+* B} (hu : Function.Injective u)
    (hc : ConnectedSpace (PrimeSpectrum B)) : ConnectedSpace (PrimeSpectrum A) := by
  have : Nontrivial B := by
    obtain ⟨x⟩ := hc.toNonempty
    exact x.nontrivial
  have := u.domain_nontrivial
  refine connectedSpace_iff_clopen.mpr ⟨inferInstance,?_⟩
  intro s hs
  obtain ⟨e,he,rfl⟩ := PrimeSpectrum.isClopen_iff.mp hs
  have he' : IsIdempotentElem (u e) := by rw [IsIdempotentElem,← map_mul,he.eq]
  rcases connected_idempotent (u e) he' with h | h
  · left
    simp [hu (h.trans (map_zero u).symm)]
  · right
    simp [hu (h.trans (map_one u).symm)]

variable [Algebra D A] [Algebra E B] {F : Rule D m} {G : Rule E m}
  {x : Fin m → A} {y : Fin m → B}

theorem model_square {b : D →+* E} (hx : Models F x) (hy : Models G y)
    (he : ∀ (Z : Type) [CommRing Z] (φ : E →+* Z) z, G φ z ↔ F (φ.comp b) z) :
    ∃ u : A →+* B, u ∘ x = y ∧ Square (algebraMap D A) b u (algebraMap E B) := by
  let g := (algebraMap E B).comp b
  let f := (hx.fiber g).symm ⟨y,(he _ _ _).mp hy.base⟩
  have hf : f.val ∘ x = y :=
    congrArg Subtype.val ((hx.fiber g).apply_symm_apply _)
  refine ⟨f.val,hf,f.property,?_,?_⟩
  · intro Z _ a c e
    let h := (hy.fiber c).symm ⟨a ∘ x,(he _ _ _).mpr
      ((hx.fiber (c.comp b) ⟨a,e⟩).property)⟩
    have hh : h.val ∘ y = a ∘ x :=
      congrArg Subtype.val ((hy.fiber c).apply_symm_apply _)
    have ha : (h.val.comp f.val).comp (algebraMap D A) = c.comp b := by
      rw [RingHom.comp_assoc,f.property]
      change h.val.comp ((algebraMap E B).comp b) = _
      rw [← RingHom.comp_assoc,h.property]
    refine ⟨h.val,?_,h.property⟩
    have eq : (⟨h.val.comp f.val,ha⟩ : Fiber A (c.comp b)) = ⟨a,e⟩ := by
      apply (hx.fiber _).injective
      apply Subtype.ext
      change h.val ∘ (f.val ∘ x) = _
      rw [hf,hh]
      rfl
    exact congrArg Subtype.val eq
  intro Z _ a c h h'
  have eq : (⟨a,rfl⟩ : Fiber B (a.comp (algebraMap E B))) = ⟨c,h'.symm⟩ := by
    apply (hy.fiber _).injective
    apply Subtype.ext
    change a ∘ y = c ∘ y
    rw [← hf]
    exact congrArg (fun t : A →+* Z => t ∘ x) h
  exact congrArg Subtype.val eq

theorem model_transfer {i : K →+* D} {σ : K →+* S} {b : D →+* E} {t : S →+* E}
    (sq : Square i σ b t) (hx : Models F x) (hy : Models G y)
    (he : ∀ (Z : Type) [CommRing Z] (φ : E →+* Z) z, G φ z ↔ F (φ.comp b) z) :
    ∃ u : A →+* B, u ∘ x = y ∧ Function.Injective u ∧
      Square ((algebraMap D A).comp i) σ u ((algebraMap E B).comp t) ∧
      (ConnectedSpace (PrimeSpectrum B) → ConnectedSpace (PrimeSpectrum A)) ∧
      (IsDomain B → IsDomain A) := by
  obtain ⟨u,h,h'⟩ := model_square hx hy he
  have w := transpose ((transpose sq).paste (transpose h'))
  have hu := square_injective w
  exact ⟨u,h,hu,w,connected_descent hu,fun _ => hu.isDomain u⟩

end RPH.Ordered.SmallField
