module

public import RPH.ModelPoints
public import RPH.IntegralObservation

@[expose] public section


/-! The Laurent and integer coordinates of the generic points are simultaneously
integral at every prime above a place outside the fixed set. -/
noncomputable section
open NumberField Filter RPH.Parameters RPH.GenericGerms RPH.GenericBounds
open RPH.GenericObservations RPH.GenericLaurent RPH.Projection RPH.Laurent
open scoped Classical

namespace RPH.ModelHeight
variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]

theorem integral_above (w : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) (x : K)
    (hx : FinitePlace.mk (w.under (𝓞 K)) x ≤ 1) :
    w.valuation F (algebraMap K F x) ≤ 1 := by
  let v := w.under (𝓞 K)
  have hv : v.valuation K x ≤ 1 := by
    by_contra! h
    have hu := WithZeroMulInt.toNNReal_strictMono
      (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v) h
    apply hx.not_gt
    change 1 < FinitePlace.mk v x
    rw [FinitePlace.mk_apply,FinitePlace.norm_embedding']
    simpa using hu
  obtain ⟨n,d,he⟩ := v.exists_primeCompl_mul_eq_of_integer x hv
  have eq (b : 𝓞 K) : algebraMap K F (algebraMap (𝓞 K) K b) =
      algebraMap (𝓞 F) F (algebraMap (𝓞 K) (𝓞 F) b) := by
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  have hd : w.valuation F (algebraMap K F (algebraMap (𝓞 K) K d.val)) = 1 := by
    rw [eq,w.valuation_eq_one_iff_notMem]
    exact d.property
  rw [← mul_one (w.valuation F (algebraMap K F x)),← hd,← map_mul,← map_mul,he,eq,hd]
  exact w.valuation_le_one (K := F) _

abbrev Index (s l : ℕ) := (Fin s × Bool) ⊕ Fin l

def direction {s : ℕ} (j : Fin s × Bool) : Fin s → ℤ :=
  Pi.single j.1 (if j.2 then 1 else -1)

def monomial (E : Type) [Field E] (s l : ℕ) : Index s l → RingOf E s l :=
  Sum.elim (fun j => torusMon E l (direction j)) (affineMon E s)

variable {k l c p : ℕ} {a : ℕ → Fin k → ℝ} (f : LocalFrame a K) (P : Split (f.W c) p l)
  (z : ℕ → Fin k → ℤ) (m : ℕ → ℕ)

def value (n : ℕ) : Index f.s l → K :=
  Sum.elim (fun j => atT f (m n) (direction j)) (atZ f P z (m n))

theorem integral_coordinates (S : Finset (FinitePlace K)) (hs : Weighted.Admissible f S)
    (w : IsDedekindDomain.HeightOneSpectrum (𝓞 F))
    (hw : FinitePlace.mk (w.under (𝓞 K)) ∉ S) (n : ℕ) (j : Index f.s l) :
    w.valuation F (algebraMap K F (value f P z m n j)) ≤ 1 := by
  apply integral_above
  cases j with
  | inl i =>
    change (FinitePlace.mk (w.under (𝓞 K))).val (f.value (direction i) ^ m n) ≤ 1
    rw [map_pow,hs _ hw,one_pow]
  | inr i =>
    let v := FinitePlace.mk (w.under (𝓞 K))
    have h : IsNonarchimedean v.val := fun x y => v.add_le x y
    exact h.apply_intCast_le_one (map_zero_le v.val 1) (map_one v.val) (map_neg_eq_map v.val)

variable {E Ω R : Type} [Field E] [Field Ω] [CommRing R] [Algebra K R]
  [Algebra (RingOf E f.s l) Ω] (φ : E →+* Sequences K) (τ : Ω →+* Sequences K)
  (hτ : ∀ x, τ (algebraMap (RingOf E f.s l) Ω x) = observe f φ P z m x)

include hτ in
theorem coordinates (j : Index f.s l) :
    τ (algebraMap (RingOf E f.s l) Ω (monomial E f.s l j)) =
      emit K (fun n => value f P z m n j) := by
  rw [hτ,observe]
  cases j with
  | inl i => exact eval_torus _ _ _ _ _ _
  | inr i => exact eval_affine _ _ _ _ _ _

include hτ in
theorem affine_points [Algebra.FiniteType K R] (e : R →+* Ω) (he : Function.Injective e)
    (hc : ∀ b, τ (e (algebraMap K R b)) = emit K (fun _ => b))
    (u : Index f.s l → R)
    (hu : ∀ j, e (u j) = algebraMap (RingOf E f.s l) Ω (monomial E f.s l j)) :
    ∃ x : ℕ → R →ₐ[K] K, (∀ r, emit K (fun n => x n r) = τ (e r)) ∧
      (∀ r, r ≠ 0 → ∀ᶠ n in atTop, x n r ≠ 0) ∧
      ∀ᶠ n in atTop, ∀ j, x n (u j) = value f P z m n j := by
  obtain ⟨x,hx,hn⟩ := Model.generic e he τ hc
  refine ⟨x,hx,hn,eventually_all.mpr fun j => emit_eq.mp ?_⟩
  rw [hx,hu,coordinates f P z m φ τ hτ]

end RPH.ModelHeight
