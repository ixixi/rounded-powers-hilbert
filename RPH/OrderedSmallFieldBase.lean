module

public import RPH.OrderedGeometricEtale

@[expose] public section


/-! §8.3. A common field of definition for the generic leading coefficients,
the fixed product and the sign change in the lift equations. -/
noncomputable section
namespace RPH.Ordered.SmallField
variable {d N : ℕ} {S : Type} [Field S] [CharZero S]

def base (z : Fin d → S) (l ρ : Sˣ) (N : ℕ) : IntermediateField ℚ S :=
  IntermediateField.adjoin ℚ (insert (l : S) (insert (ρ : S)
    (insert ((ρ : S)^N) (Set.range z))))

theorem base_fg (z : Fin d → S) (l ρ : Sˣ) (N : ℕ) : (base z l ρ N).FG :=
  IntermediateField.fg_adjoin_of_finite ((((Set.finite_range z).insert _).insert _).insert _)

theorem base_data (z : Fin d → S) (l ρ : Sˣ) (N : ℕ) :
    (∀ i, z i ∈ base z l ρ N) ∧ (l : S) ∈ base z l ρ N ∧
    (ρ : S) ∈ base z l ρ N ∧ (ρ : S)^N ∈ base z l ρ N := by
  refine ⟨fun i => ?_, ?_, ?_, ?_⟩ <;> apply IntermediateField.subset_adjoin
  · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨i,rfl⟩))
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))

abbrev Closed (z : Fin d → S) (l ρ : Sˣ) (N : ℕ) := AlgebraicClosure (base z l ρ N)

/-- The same embedding of the algebraic closure is used for all coefficients.
Its composite to the complex numbers need not fix the original constants. -/
theorem descend [IsAlgClosed S] (z : Fin d → S) (l ρ : Sˣ) (hl : l^N = -1)
    (σ : S →+* ℂ) :
    let K := Closed z l ρ N
    ∃ (ι : K →+* S) (e : K →+* ℂ) (w : Fin d → K) (a b : Kˣ),
      ι.comp (algebraMap (base z l ρ N) K) = algebraMap (base z l ρ N) S ∧
      e = σ.comp ι ∧ Function.Injective e ∧ ι ∘ w = z ∧
      ι a = l ∧ ι b = ρ ∧ ι ((b : K)^N) = (ρ : S)^N ∧ a^N = -1 := by
  let k := base z l ρ N
  let K := Closed z l ρ N
  let u : K →ₐ[k] S := IsAlgClosed.lift
  obtain ⟨hz,h₁,h₂,_⟩ := base_data z l ρ N
  let w (i : Fin d) := algebraMap k K (⟨z i,hz i⟩ : k)
  have lift_unit (x : Sˣ) (hx : (x : S) ∈ k) : ∃ a : Kˣ, u a = x := by
    let t := algebraMap k K (⟨x,hx⟩ : k)
    have he : u t = x := u.commutes _
    have ht : t ≠ 0 := fun e => x.ne_zero (by rw [← he,e,map_zero])
    exact ⟨Units.mk0 t ht, he⟩
  obtain ⟨a,ha⟩ := lift_unit l h₁
  obtain ⟨b,hb⟩ := lift_unit ρ h₂
  refine ⟨u.toRingHom, σ.comp u.toRingHom, w, a, b, RingHom.ext u.commutes,
    rfl, (σ.comp u.toRingHom).injective, funext fun i => u.commutes _, ha, hb, ?_, ?_⟩
  · change u ((b : K)^N) = _
    rw [map_pow,hb]
  · apply Units.ext
    apply u.injective
    simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, map_pow, map_neg, map_one]
    rw [show u.toRingHom (a : K) = l from ha]
    exact congrArg Units.val hl

end RPH.Ordered.SmallField
