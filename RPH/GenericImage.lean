import RPH.GenericTranslation

/-! The translated monomials in the same image, including the choice of
a complex-place representative. -/
noncomputable section
open Filter NumberField Module RPH.Projection RPH.Moving RPH.GenericBasis
open RPH.GenericWeights RPH.GenericJet RPH.GenericLinear RPH.GenericPositive
open RPH.GenericBox RPH.GenericTranslation
open scoped Classical
namespace RPH.GenericImage
variable {k s l p c d : ℕ} {L B : ℤ} {K E F A : Type} [Field E] [CommRing F] [Algebra E F]

theorem in_image [Fintype A] {u : A → Fin s → ℤ} {I : A → Fin l → ℕ}
    {T : Finset (Fin s → ℤ)} {q : ↥T → Fin l → E} {x y : A → F}
    (h : Translation u I q x y) :
    ∃ y' : A → Submodule.span E (Set.range x), (∀ i, (y' i).val = y i) ∧
      Translation u I q (imageRow E x) y' := by
  let U := Submodule.span E (Set.range x)
  have hm (i) : y i ∈ U := by
    have hx : x i ∈ U := Submodule.subset_span ⟨i,rfl⟩
    have h' : x i - y i ∈ U := Submodule.span_mono
      (Set.image_subset_range _ _) (triangular u I h i)
    simpa using U.sub_mem hx h'
  let y' : A → U := fun i => ⟨y i,hm i⟩
  refine ⟨y',fun _ => rfl,fun i => ?_⟩
  let R := {j | size (I j) + 1 < size (I i)}
  let g := U.subtype
  have he : g ∘ imageRow E x = x := rfl
  have hh : g (imageRow E x i - y' i -
      ∑ j, first u I q i j • imageRow E x j) ∈
      Submodule.map g (Submodule.span E (imageRow E x '' R)) := by
    rw [Submodule.map_span,Set.image_image]
    have he' (i) : g (imageRow E x i) = x i := rfl
    have hh' (i) : g (y' i) = y i := rfl
    simp only [map_sub,map_sum,map_smul,he',hh']
    exact h i
  obtain ⟨z,hz,he⟩ := hh
  exact U.subtype_injective he ▸ hz

variable [Field K] [NumberField K] {a : Fin k → ℝ} (f : Frame a K)

theorem real_embedding {σ τ : K ≃ₐ[ℚ] K}
    (h : placeOf f (.inl σ) = placeOf f (.inl τ)) (i : Fin k) (n : ℕ) (x : K) :
    σ x = f.b i ^ n ↔ τ x = f.b i ^ n := by
  let φ := f.incl.toRingHom.comp σ.toRingEquiv.toRingHom
  let ψ := f.incl.toRingHom.comp τ.toRingEquiv.toRingHom
  have hh : InfinitePlace.mk φ = InfinitePlace.mk ψ := Subtype.ext h
  have hσ : σ x = f.b i ^ n ↔ φ x = (a i : ℂ)^n := by
    rw [← f.lift i,← map_pow]
    exact (f.incl.injective.eq_iff).symm
  have hτ : τ x = f.b i ^ n ↔ ψ x = (a i : ℂ)^n := by
    rw [← f.lift i,← map_pow]
    exact (f.incl.injective.eq_iff).symm
  rw [hσ,hτ]
  rcases InfinitePlace.mk_eq_iff.mp hh with e|e
  · rw [e]
  · rw [← e]
    change φ x = _ ↔ star (φ x) = _
    simpa using (star_injective.eq_iff (a := φ x) (b := (a i : ℂ)^n)).symm

theorem chart_eq {v v' : RPH.Place K}
    (h : placeOf f v = placeOf f v') (c : ℕ) (x : K) :
    chart f.b f.M c v x = chart f.b f.M c v' x := by
  cases v with
  | inr p =>
    cases v' with
    | inr => rfl
    | inl τ => exact (different_kinds
        (InfinitePlace.mk (f.incl.toRingHom.comp τ.toRingEquiv.toRingHom)) (FinitePlace.mk p) h.symm).elim
  | inl σ =>
    cases v' with
    | inr p => exact (different_kinds
        (InfinitePlace.mk (f.incl.toRingHom.comp σ.toRingEquiv.toRingHom)) (FinitePlace.mk p) h).elim
    | inl τ =>
      funext i
      have he : σ.symm (f.b i ^ c) = τ.symm (f.b i ^ c) := by
        apply τ.injective
        rw [τ.apply_symm_apply]
        exact (real_embedding f h i c _).mp (σ.apply_symm_apply _)
      simp [chart,real_embedding f h i f.M x,he]

variable [Algebra K E]

theorem shifted_rows [Fintype (Cell f.s l d L B)]
    (P : Split (f.W c) p l) (S : Finset (FinitePlace K))
    (t : (Fin f.s → ℤ) → F) (z : Fin l → F) (ht : ∀ a b, t (a+b) = t a * t b)
    (hT : ∀ e ∈ f.support, ∀ i, |e i| ≤ L) :
    let x : Cell f.s l d L B → F := original t z
    ∃ y : Moving.Place S → Cell f.s l d L B → Submodule.span E (Set.range x),
      ∀ w v, absolute w = placeOf f v →
        Translation (fun i => i.val.1) (fun i => i.val.2) (free_chart f E P v)
          (imageRow E x) (y w) ∧
        ∀ i, (y w i).val = original t (shift (free_chart f E P v) t z) i := by
  intro x
  choose r hr using fun w : Moving.Place S => represents_all f w
  have hy (w : Moving.Place S) := in_image
    (translated (d := d) (L := L) (B := B) (free_chart f E P (r w)) t z ht hT)
  choose y he ht' using hy
  refine ⟨y,fun w v hv => ?_⟩
  have hp : free_chart f E P v = free_chart f E P (r w) := by
    funext i j
    simp only [free_chart,chart_eq f (hv.symm.trans (hr w)) c (f.value i)]
  rw [hp]
  exact ⟨ht' w,he w⟩

end RPH.GenericImage
