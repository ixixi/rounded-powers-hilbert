module

public import RPH.OrderedSmallFieldTransfer

@[expose] public section


/-! Pull back any represented ordered-lift problem on the descended open.
The elements representing the individual lifts are carried along by the map. -/
noncomputable section
namespace RPH.Ordered.SmallField
open Geometric Family
open scoped TensorProduct
variable {K S D E A B : Type} [Field K] [Field S] [CommRing D] [CommRing E] [CommRing A]
  [CommRing B] {m : ℕ} [Algebra D A] {F : Rule D m} {x : Fin m → A}

theorem models_extend [Algebra E B] {b : D →+* E} {u : A →+* B}
    (h : Square (algebraMap D A) b u (algebraMap E B)) (hx : Models F x) :
    Models (fun φ => F (φ.comp b)) (u ∘ x) := by
  constructor
  · intro Z _ _ f
    let a : Fiber A ((algebraMap E Z).comp b) :=
      ⟨f.toRingHom.comp u, by
        rw [RingHom.comp_assoc,h.comm,← RingHom.comp_assoc,
          show f.toRingHom.comp (algebraMap E B) = algebraMap E Z from RingHom.ext f.commutes]⟩
    exact (hx.fiber _ a).property
  intro Z _ _ z hz
  let g := (hx.fiber ((algebraMap E Z).comp b)).symm ⟨z,hz⟩
  obtain ⟨f,hf,hf'⟩ := h.lift g.val (algebraMap E Z) g.property
  have hg : g.val ∘ x = z := congrArg Subtype.val ((hx.fiber _).apply_symm_apply _)
  refine ⟨⟨f,DFunLike.congr_fun hf'⟩,fun i => (DFunLike.congr_fun hf (x i)).trans
    (congrFun hg i),?_⟩
  intro t ht
  have et : t.toRingHom.comp (algebraMap E B) = algebraMap E Z := RingHom.ext t.commutes
  apply AlgHom.toRingHom_injective
  refine h.ext ?_ (et.trans hf'.symm)
  change t.toRingHom.comp u = f.comp u
  rw [hf]
  let a : Fiber A ((algebraMap E Z).comp b) :=
    ⟨t.toRingHom.comp u, by rw [RingHom.comp_assoc,h.comm,← RingHom.comp_assoc,et]⟩
  have eq : a = g := (hx.fiber _).injective (Subtype.ext ((funext ht).trans hg.symm))
  exact congrArg Subtype.val eq

def Extends (b : D →+* E) : Prop :=
  ∀ {m : ℕ} {A : Type} [CommRing A] [Algebra D A] {F : Rule D m} {x : Fin m → A},
    Models F x → ∃ (B : Type) (_ : CommRing B) (_ : Algebra E B) (u : A →+* B),
      Square (algebraMap D A) b u (algebraMap E B) ∧
      Models (fun φ => F (φ.comp b)) (u ∘ x) ∧ Function.Injective u ∧
      (ConnectedSpace (PrimeSpectrum B) → ConnectedSpace (PrimeSpectrum A)) ∧
      (IsDomain B → IsDomain A)

theorem extend_cover {i : K →+* D} {σ : K →+* S} {b : D →+* E} {t : S →+* E}
    (sq : Square i σ b t) : Extends b := by
  intro m A _ _ F x hx
  let _ := b.toAlgebra
  let B := E ⊗[D] A
  let u := (Algebra.TensorProduct.includeRight (R := D) (A := E) (B := A)).toRingHom
  have h : Square (algebraMap D A) b u (algebraMap E B) := transpose (tensor D E A)
  have hu := square_injective (transpose ((transpose sq).paste (transpose h)))
  exact ⟨B,inferInstance,inferInstance,u,h,models_extend h hx,hu,
    connected_descent hu,fun _ => hu.isDomain u⟩

theorem open_cover {ι : Type} {σ : K →+* S} {r : MvPolynomial ι K} {t : MvPolynomial ι S}
    (h : OpenChange σ r t) :
    ∃ b : Away r →+* Away t, Square (MvPolynomial.map σ) (algebraMap (MvPolynomial ι K) (Away r))
      (algebraMap (MvPolynomial ι S) (Away t)) b ∧ Extends b := by
  obtain ⟨b,hb,hs⟩ := h.2.2.2
  exact ⟨b,hb,extend_cover hs⟩

end RPH.Ordered.SmallField
