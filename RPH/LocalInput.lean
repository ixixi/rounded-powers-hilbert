module

public import RPH.CenterShift
public import RPH.LocalResidue

@[expose] public section


/-! Passing from place-indexed Laurent polynomials on a Galois-stable
character group to the normalized centre used for specialization. -/
noncomputable section
open NumberField IsDedekindDomain
open scoped Classical
namespace RPH
variable {k d : ℕ} {K : Type} [Field K] [NumberField K]

/-- Laurent data for a single progression. Coefficients are indexed
by exponents. All finite charts vanish. The identity embedding serves
as the reference in the transport law. -/
structure LocalInput (k : ℕ) (K : Type) [Field K] [NumberField K] where
  [galois : IsGalois ℚ K]
  incl : K →ₐ[ℚ] ℂ
  s : ℕ
  g : Multiplicative (Fin s → ℤ) →* Kˣ
  free : Function.Injective g
  stable : ∀ (σ : K ≃ₐ[ℚ] K) (u : Fin s → ℤ), ∃ v : Fin s → ℤ,
    (g (Multiplicative.ofAdd v) : K) = σ (g (Multiplicative.ofAdd u))
  support : Finset (Fin s → ℤ)
  p : Place K → (Fin s → ℤ) → Fin k → K
  covers : ∀ v u, p v u ≠ 0 → u ∈ support
  finite_zero : ∀ v u, p (.inr v) u = 0
  same : ∀ (σ : K ≃ₐ[ℚ] K), (∀ x, ‖incl (σ x)‖ = ‖incl x‖) → p (.inl σ) = p (.inl 1)
  transport : ∀ (σ : K ≃ₐ[ℚ] K) u v,
    (g (Multiplicative.ofAdd v) : K) = σ (g (Multiplicative.ofAdd u)) →
      p (.inl 1) v = σ ∘ p (.inl σ) u

namespace LocalInput
variable (P : LocalInput k K)

def value (u : Fin P.s → ℤ) : K := P.g (Multiplicative.ofAdd u)

theorem value_injective : Function.Injective P.value := by
  intro u v h
  exact Multiplicative.ofAdd.injective (P.free (Units.ext h))

def act (σ : K ≃ₐ[ℚ] K) (u : Fin P.s → ℤ) : Fin P.s → ℤ := (P.stable σ u).choose

theorem value_act (σ : K ≃ₐ[ℚ] K) (u : Fin P.s → ℤ) :
    P.value (P.act σ u) = σ (P.value u) := (P.stable σ u).choose_spec

theorem act_symm (σ : K ≃ₐ[ℚ] K) (u : Fin P.s → ℤ) :
    P.act σ.symm (P.act σ u) = u := by
  apply P.value_injective
  rw [value_act,value_act,σ.symm_apply_apply]

def active (v : Place K) := P.support.filter (fun u => P.p v u ≠ 0)

theorem active_iff (v : Place K) (u : Fin P.s → ℤ) :
    u ∈ P.active v ↔ P.p v u ≠ 0 :=
  ⟨fun h => (Finset.mem_filter.mp h).2,fun h => Finset.mem_filter.mpr ⟨P.covers v u h,h⟩⟩

theorem act_active (σ : K ≃ₐ[ℚ] K) (u : Fin P.s → ℤ) :
    P.act σ u ∈ P.active (.inl 1) ↔ u ∈ P.active (.inl σ) := by
  rw [active_iff,active_iff,P.transport σ _ _ (P.value_act σ u)]
  constructor
  · intro h e
    exact h (by funext i; simp [e])
  intro h e
  apply h
  funext i
  apply σ.injective
  exact (congrFun e i).trans (map_zero σ).symm

def atPlace (v : Place K) (n : ℕ) (i : Fin k) : K :=
  ∑ u ∈ P.support, P.value u ^ n * P.p v u i

theorem atPlace_active (v : Place K) (n : ℕ) (i : Fin k) :
    P.atPlace v n i = ∑ u ∈ P.active v, P.value u ^ n * P.p v u i := by
  symm
  apply Finset.sum_filter_of_ne
  intro u _ h e
  exact h (by simp [e])

theorem atPlace_transport (σ : K ≃ₐ[ℚ] K) (n : ℕ) (i : Fin k) :
    σ (P.atPlace (.inl σ) n i) = P.atPlace (.inl 1) n i := by
  rw [atPlace_active,atPlace_active,map_sum]
  refine Finset.sum_bij' (fun u _ => P.act σ u) (fun u _ => P.act σ.symm u)
    (fun u hu => (P.act_active σ u).mpr hu) ?_ (fun u _ => P.act_symm σ u)
    (fun u _ => P.act_symm σ.symm u) ?_
  · intro u hu
    apply (P.act_active σ _).mp
    have e : P.act σ (P.act σ.symm u) = u := P.act_symm σ.symm u
    rwa [e]
  intro u _
  rw [P.transport σ _ _ (P.value_act σ u),value_act,Function.comp_apply,map_mul,map_pow]

def center (n : ℕ) (i : Fin k) : ℝ := (P.incl (P.atPlace (.inl 1) n i)).re

theorem center_real (n : ℕ) (i : Fin k) :
    P.incl (P.atPlace (.inl 1) n i) = P.center n i := by
  let := P.galois
  obtain ⟨τ,hτ⟩ := ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := ℚ)
    P.incl.toRingHom ((starRingEnd ℂ).comp P.incl.toRingHom) (Subsingleton.elim _ _)
  let σ := τ.symm
  have he (x : K) : P.incl (σ x) = (starRingEnd ℂ) (P.incl x) := DFunLike.congr_fun hτ x
  have h := P.same σ (fun x => (congrArg norm (he x)).trans (Complex.norm_conj _))
  have hu : P.atPlace (.inl σ) n i = P.atPlace (.inl 1) n i := by
    simp only [atPlace,h]
  have hc : (starRingEnd ℂ) (P.incl (P.atPlace (.inl 1) n i)) = P.incl (P.atPlace (.inl 1) n i) := by
    rw [← he,← hu,P.atPlace_transport,hu]
  obtain ⟨r,hr⟩ := Complex.conj_eq_iff_real.mp hc
  unfold center
  rw [hr,Complex.ofReal_re]

def seed (x : K) : Fin k → K :=
  Function.extend P.value (P.p (.inl 1)) (fun _ => 0) x

theorem seed_value (u : Fin P.s → ℤ) :
    P.seed (P.value u) = P.p (.inl 1) u := P.value_injective.extend_apply _ _ _

theorem seed_covers (x : K) (h : P.seed x ≠ 0) (σ : K ≃ₐ[ℚ] K) :
    ∃ u ∈ P.support, P.value u = σ x := by
  by_cases he : ∃ u, P.value u = x
  · obtain ⟨u,rfl⟩ := he
    rw [P.seed_value,← active_iff] at h
    have hu : P.act σ u ∈ P.active (.inl σ.symm) := by
      rw [← act_active,act_symm]
      exact h
    exact ⟨_,(Finset.mem_filter.mp hu).1,P.value_act σ u⟩
  exact (h (Function.extend_apply' _ (fun _ => 0) x he)).elim

def frame : LocalFrame P.center K where
  galois := P.galois
  incl := P.incl
  M := 1
  pos := Nat.one_pos
  s := P.s
  g := P.g
  free := P.free
  support := P.support
  seed := fun r x => x^r • P.seed x
  covers := by
    intro r x h σ
    exact P.seed_covers x (fun he => h (by rw [he,smul_zero])) σ
  lift := by
    intro c n i
    rw [one_mul,← P.center_real]
    apply congrArg P.incl
    apply Finset.sum_congr rfl
    intro u _
    change P.value u ^ n * (P.value u ^ c * P.seed (P.value u) i) = _
    rw [P.seed_value,← mul_assoc,← pow_add]

theorem frame_coeff (v : Place K) (u : Fin P.s → ℤ) :
    P.frame.coeff 0 v (P.value u) = P.p v u := by
  cases v with
  | inr p => exact (P.finite_zero p u).symm
  | inl σ =>
    change σ.symm ∘ ((σ (P.value u))^0 • P.seed (σ (P.value u))) = _
    rw [pow_zero,one_smul,← P.value_act σ u,P.seed_value,
      P.transport σ _ _ (P.value_act σ u)]
    funext i
    exact σ.symm_apply_apply _


def W : Submodule K (Fin k → K) :=
  Submodule.span K {y | ∃ (u : Fin P.s → ℤ) (v w : Place K), grows P.incl v (P.value u) ∧
    grows P.incl w (P.value u) ∧ y = P.p v u - P.p w u}

theorem frame_W : P.frame.W 0 = P.W := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨x,v,w,hv,hw,rfl⟩
    by_cases h : ∃ u, P.value u = x
    · obtain ⟨u,rfl⟩ := h
      rw [frame_coeff,frame_coeff]
      exact Submodule.subset_span ⟨u,v,w,hv,hw,rfl⟩
    have hz (v : Place K) : P.frame.coeff 0 v x = 0 := by
      by_contra hn
      obtain ⟨u,_,he⟩ := P.frame.support_of_chart hn
      exact h ⟨u,he⟩
    rw [hz,hz,sub_zero]
    exact Submodule.zero_mem _
  apply Submodule.span_le.mpr
  rintro _ ⟨u,v,w,hv,hw,rfl⟩
  rw [← frame_coeff,← frame_coeff]
  exact Submodule.subset_span ⟨P.value u,v,w,hv,hw,rfl⟩

theorem frame_projected (π : (Fin k → K) →ₗ[K] (Fin d → K)) (hk : LinearMap.ker π = P.W)
    (u : Fin P.s → ℤ) {v : Place K} (hv : grows P.incl v (P.value u)) :
    P.frame.projected π 0 u = π (P.p v u) := by
  exact (P.frame.projected_eq π 0 (hk.trans P.frame_W.symm) u (v := v) hv).trans
    (congrArg π (P.frame_coeff v u))

theorem frame_good : P.frame.Good ↔ P.frame.GoodAt 0 :=
  ⟨fun h => h 0 Nat.one_pos,fun h c hc => (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ
    (show c < 1 from hc))).symm ▸ h⟩

/-- It suffices to know the bounded-error hypothesis at one embedding,
applied to the coordinatewise floors of the given centres. -/
theorem boundedDiff {a : ℕ → Fin k → ℝ} {M c : ℕ}
    (h : ∃ C : ℝ, ∀ n i, ‖(floorSeqAt a (M*n+c) i : ℂ) -
      P.incl (P.atPlace (.inl 1) n i)‖ ≤ C) :
    BoundedDiff (fun n => a (M*n+c)) P.center := by
  obtain ⟨C,hC⟩ := h
  obtain ⟨D,hD⟩ := boundedRoundingAt_floor a
  refine ⟨D+C,fun n i => ?_⟩
  have hb := hC n i
  rw [center_real] at hb
  have he : |(floorSeqAt a (M*n+c) i : ℝ) - P.center n i| ≤ C := by
    simpa only [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sub,
      Complex.ofReal_intCast] using hb
  exact (abs_sub_le _ (floorSeqAt a (M*n+c) i : ℝ) _).trans
    (add_le_add ((abs_sub_comm _ _).trans_le (hD _ _)) he)

theorem uniformOn_iff (a : ℕ → Fin k → ℝ) {M c : ℕ} (hc : c < M)
    (h : BoundedDiff (fun n => a (M*n+c)) P.center) :
    UniformOn a {m | m % M = c} ↔ UniformAt P.center :=
  (uniformAt_progression a hc).symm.trans h.uniformAt_iff

theorem window {a : ℕ → Fin k → ℝ} {M c : ℕ}
    (h : BoundedDiff (fun n => a (M*n+c)) P.center) (C : ℝ) :
    ∃ D : ℝ, ∀ n (z : Fin k → ℤ), (∀ i, |(z i : ℝ) - a (M*n+c) i| ≤ C) →
      ∀ i, |(z i : ℝ) - P.center n i| ≤ D := by
  obtain ⟨B,hB⟩ := h
  exact ⟨C+B,fun n z hz i => (abs_sub_le _ (a (M*n+c) i) _).trans
    (add_le_add (hz i) (hB n i))⟩

end LocalInput
end RPH
