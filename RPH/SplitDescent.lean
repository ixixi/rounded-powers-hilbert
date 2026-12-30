module

public import RPH.SplitPower
public import RPH.SplitBase

@[expose] public section


/-! Descent from the complex numbers. Integral sections have only finitely
many conjugates. Each Laurent coefficient therefore lies in the smaller
algebraically closed field. A scalar retraction then descends the entire
product decomposition. -/
noncomputable section
open scoped Classical TensorProduct
open RPH.Laurent AddMonoidAlgebra
namespace RPH.Splitting
variable {F : Type} [Field F] {s l : ℕ}

theorem scalar_retraction (j : F →+* ℂ) (s l : ℕ) :
    ∃ p : RingOf ℂ s l →+ RingOf F s l, (∀ a, p (scalar s l j a) = a) ∧
      ∀ a b, p (scalar s l j a * b) = a * p b := by
  let _ := j.toAlgebra
  obtain ⟨q,hq⟩ := (Algebra.linearMap F ℂ).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr j.injective)
  have hq' (a : F) : q (j a) = a := DFunLike.congr_fun hq a
  have hm (a : F) (b : ℂ) : q (j a * b) = a * q b := by
    change q (algebraMap F ℂ a * b) = _
    rw [← Algebra.smul_def,map_smul,smul_eq_mul]
  let p : RingOf ℂ s l →+ RingOf F s l := {
    toFun := AddMonoidAlgebra.map q.toAddMonoidHom
    map_zero' := AddMonoidAlgebra.map_zero _
    map_add' := AddMonoidAlgebra.map_add _
  }
  have he (v : Exponent s l) (b : ℂ) : p (single v b) = single v (q b) :=
    AddMonoidAlgebra.map_single _ _ _
  refine ⟨p,fun a => ?_,fun a b => ?_⟩
  · induction a using AddMonoidAlgebra.induction_linear with
    | zero => rw [map_zero,map_zero]
    | add _ _ ha hb => rw [map_add,map_add,ha,hb]
    | single v x => rw [scalar,mapRingHom_single,he,hq']
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => rw [map_zero,zero_mul,map_zero,zero_mul]
  | add _ _ ha hb => rw [map_add,add_mul,map_add,ha,hb,add_mul]
  | single v x =>
    induction b using AddMonoidAlgebra.induction_linear with
    | zero => rw [mul_zero,map_zero,mul_zero]
    | add _ _ ha hb => rw [mul_add,map_add,ha,hb,map_add,mul_add]
    | single w y => rw [scalar,mapRingHom_single,single_mul_single,he,he,single_mul_single,hm]

variable [Countable F] [IsAlgClosed F]

theorem finite_conjugates (j : F →+* ℂ) (x : ℂ) (U : Set ℂ) (hu : U.Finite)
    (hx : ∀ σ : ℂ ≃+* ℂ, (∀ c, σ (j c) = j c) → σ x ∈ U) : x ∈ j.range := by
  let _ := j.toAlgebra
  have ha : IsAlgebraic F x := by
    by_contra ht
    have hc : Countable (Polynomial F) := Polynomial.toFinsupp_injective.countable
    apply Set.infinite_range_of_injective (f := fun n : ℕ => x+n)
      (fun _ _ h => Nat.cast_injective (add_left_cancel h))
    refine hu.subset ?_
    rintro _ ⟨n,rfl⟩
    have hy : Transcendental F (x+n) := by
      intro h
      exact ht (by simpa using h.sub (isAlgebraic_natCast (R := F) (A := ℂ) n))
    obtain ⟨σ,hσ⟩ := Constants.extend_maps
      (Polynomial.aeval x : Polynomial F →ₐ[F] ℂ).toRingHom
      (Polynomial.aeval (x+n) : Polynomial F →ₐ[F] ℂ).toRingHom
      (transcendental_iff_injective.mp ht) (transcendental_iff_injective.mp hy)
    change ∀ p : Polynomial F, σ (Polynomial.aeval x p) = Polynomial.aeval (x+n) p at hσ
    have hs : σ x = x+n := by simpa using hσ Polynomial.X
    have hs' (c : F) : σ (algebraMap F ℂ c) = algebraMap F ℂ c := by
      simpa using hσ (Polynomial.C c)
    change x + ↑n ∈ U
    rw [← hs]
    exact hx σ hs'
  have h := mem_algebraicClosure_iff.mpr ha
  rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure F ℂ),
    IntermediateField.mem_bot] at h
  exact h

theorem section_coefficients (j : F →+* ℂ) (x : RingOf ℂ s l)
    (P : Polynomial (RingOf F s l)) (hp : P.Monic) (hx : P.eval₂ (scalar s l j) x = 0) :
    x ∈ (scalar s l j).range := by
  change x ∈ Set.range (AddMonoidAlgebra.map (M := Exponent s l) j.toAddMonoidHom)
  rw [AddMonoidAlgebra.range_map]
  intro i
  let roots := (P.map (scalar s l j)).roots.toFinset
  let f := fun y : RingOf ℂ s l => y.coeff i
  apply finite_conjugates j _ _ ((Finset.finite_toSet roots).image f)
  intro σ hσ
  let g := scalar s l σ.toRingHom
  have hg : g.comp (scalar s l j) = scalar s l j := by
    have he : σ.toRingHom.comp j = j := RingHom.ext hσ
    unfold g scalar
    rw [← mapRingHom_comp,he]
  refine ⟨g x,?_,?_⟩
  · apply Multiset.mem_toFinset.mpr
    apply (Polynomial.mem_roots (hp.map _).ne_zero).mpr
    have h := congrArg g hx
    rw [Polynomial.hom_eval₂,hg,map_zero] at h
    exact (Polynomial.eval_map _ _).trans h
  · exact coeff_mapRingHom _ _ _

variable {R B ι : Type} [CommRing R] [CommRing B] [Algebra R B]

theorem descend_trivial [Module.Finite R B] (j : F →+* ℂ) (v : R →+* RingOf F s l)
    (h : Trivial B ((scalar s l j).comp v) ι) : Trivial B v ι := by
  let _ := v.toAlgebra
  let _ := ((scalar s l j).comp v).toAlgebra
  let k : RingOf F s l →ₐ[R] RingOf ℂ s l := {
    __ := scalar s l j
    commutes' := fun _ => rfl
  }
  obtain ⟨p,hp,hm⟩ := scalar_retraction j s l
  let q : RingOf ℂ s l →ₗ[R] RingOf F s l := {
    __ := p
    map_smul' := fun r x => by
      rw [RingHom.id_apply,Algebra.smul_def,Algebra.smul_def]
      exact hm (v r) x
  }
  obtain ⟨e⟩ := h
  apply descend_tensor k q hp hm e
  intro g b
  obtain ⟨P,hP,hb⟩ := Algebra.IsIntegral.isIntegral (R := R) b
  apply section_coefficients j _ (P.map v) (hP.map _)
  rw [Polynomial.eval₂_map]
  have hg : g.toRingHom.comp (algebraMap R B) = (scalar s l j).comp v :=
    RingHom.ext fun r => g.commutes r
  rw [← hg]
  change P.eval₂ (g.toRingHom.comp (algebraMap R B)) (g.toRingHom b) = 0
  rw [← Polynomial.hom_eval₂,hb,map_zero]

end RPH.Splitting
