module

public import RPH.DivisorOrder
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

@[expose] public section


/-! Clearing all poles on an affine open of a normal model. This works
directly with the denominator ideal and only needs the set of prime
divisors with a pole, without an enumeration of those divisors. -/
noncomputable section
open RPH.DivisorOrder
namespace RPH.LogForm
variable {C L : Type} [CommRing C] [IsDomain C] [Field L]
    [Algebra C L] [IsFractionRing C L] [IsNoetherianRing C] [IsIntegrallyClosed C]
local notation "f" => algebraMap C L

omit [IsDomain C] [IsFractionRing C L] [IsNoetherianRing C] [IsIntegrallyClosed C] in
theorem polar_scale (x : L) (a t : C) :
    t ∈ polarIdeal (f a * x) ↔ t*a ∈ polarIdeal x := by
  change (∃ b, f t * (f a * x) = f b) ↔ ∃ b, f (t*a) * x = f b
  rw [map_mul,mul_assoc]

omit [IsDomain C] [IsFractionRing C L] [IsNoetherianRing C] [IsIntegrallyClosed C] in
theorem polar_le (x : L) (a : C) : polarIdeal (D := C) x ≤ polarIdeal (f a * x) := by
  intro t ht
  rw [polar_scale]
  exact Ideal.mul_mem_right a _ ht

/-- A prime denominator ideal in a normal Noetherian domain has height one. -/
theorem polar_height (x : L) (hp : (polarIdeal (D := C) x).IsPrime) :
    (polarIdeal (D := C) x).height = 1 := by
  let p := polarIdeal (D := C) x
  have hne : p ≠ ⊥ := by
    obtain ⟨a,b,hb,he⟩ := IsFractionRing.div_surjective C x
    refine (Submodule.ne_bot_iff _).mpr ⟨b,⟨a,?_⟩,nonZeroDivisors.ne_zero hb⟩
    rw [← he,mul_comm,div_mul_cancel₀]
    exact IsFractionRing.to_map_eq_zero_iff.not.mpr (nonZeroDivisors.ne_zero hb)
  let M := Submodule.map (Algebra.linearMap C L) p
  have hn : M ≠ ⊥ := by
    obtain ⟨a,ha,ha'⟩ := (Submodule.ne_bot_iff _).mp hne
    exact (Submodule.ne_bot_iff _).mpr ⟨_,⟨a,ha,rfl⟩,
      IsFractionRing.to_map_eq_zero_iff.not.mpr ha'⟩
  have h : ∃ a ∈ p, ∃ b ∉ p, f a * x = f b := by
    by_contra! he
    have hint := isIntegral_of_smul_mem_submodule M hn
      (Submodule.FG.map _ (IsNoetherian.noetherian _)) x (by
        rintro _ ⟨a,ha,rfl⟩
        obtain ⟨b,hb⟩ := (show a ∈ polarIdeal x from ha)
        exact ⟨b,by_contra fun h => he a ha b h hb,by rw [smul_eq_mul,mul_comm]; exact hb.symm⟩)
    obtain ⟨y,hy⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hint
    exact hp.ne_top ((Ideal.eq_top_iff_one _).mpr ⟨y,by rw [map_one,one_mul,hy]⟩)
  obtain ⟨a,ha,b,hb,he⟩ := h
  have hm : p ∈ (Ideal.span {a}).minimalPrimes := by
    refine ⟨⟨hp,(Ideal.span_singleton_le_iff_mem _).mpr ha⟩,?_⟩
    intro q hq hqp z hz
    obtain ⟨u,hu⟩ := (show z ∈ polarIdeal x from hz)
    have heq : b * z = a * u := by
      apply IsFractionRing.injective C L
      rw [map_mul,← he,map_mul,← hu]
      ring
    have hm : b * z ∈ q := heq.symm ▸ Ideal.mul_mem_right u q
      ((Ideal.span_singleton_le_iff_mem _).mp hq.2)
    exact (hq.1.mem_or_mem hm).resolve_left (fun h => hb (hqp h))
  apply le_antisymm (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ hm)
  change 1 ≤ p.height
  simpa [Order.one_le_iff_ne_zero] using hne

/-- If every pole lies above the zero set of d, a single power of d
clears the function on this entire affine open, in every codimension. -/
theorem clear_poles (x : L) (d : C)
    (h : ∀ p : Ideal C, p.IsPrime → p.height = 1 → ¬LocalFraction p x → d ∈ p) :
    ∃ m : ℕ, f d ^ m * x ∈ (algebraMap C L).range := by
  let S := {p : Ideal C | ∃ n : ℕ, p = polarIdeal (f d ^ n * x)}
  obtain ⟨_,⟨n,rfl⟩,hm⟩ := set_has_maximal_iff_noetherian.mpr
    (inferInstance : IsNoetherianRing C) S ⟨_,0,rfl⟩
  let y := f d ^ n * x
  refine ⟨n,?_⟩
  change y ∈ (algebraMap C L).range
  by_contra he
  have hs : polarIdeal (D := C) (f d * y) ≤ polarIdeal y := by
    have hy : polarIdeal (D := C) (f d * y) ∈ S := ⟨n+1,by rw [pow_succ',mul_assoc]⟩
    by_contra hh
    exact hm _ hy (lt_of_le_not_ge (polar_le y d) hh)
  let T := {p : Ideal C | ∃ t : C, p = polarIdeal (f t * y) ∧ p ≠ ⊤}
  have ht : (polarIdeal (D := C) y) ∈ T := by
    refine ⟨1,by simp,fun hh => ?_⟩
    obtain ⟨z,hz⟩ := (Ideal.eq_top_iff_one _).mp hh
    exact he ⟨z,by simpa using hz.symm⟩
  obtain ⟨_,⟨t,rfl,hne⟩,hq⟩ := set_has_maximal_iff_noetherian.mpr
    (inferInstance : IsNoetherianRing C) T ⟨_,ht⟩
  let p := polarIdeal (D := C) (f t * y)
  have hp : p.IsPrime := by
    refine ⟨hne,?_⟩
    intro a b hab
    by_cases ha : a ∈ p
    · exact .inl ha
    have hmem : polarIdeal (D := C) (f a * (f t * y)) ∈ T := by
      refine ⟨a*t,by rw [map_mul,mul_assoc],fun htop => ha ?_⟩
      have h1 := (polar_scale (f t * y) a 1).mp ((Ideal.eq_top_iff_one _).mp htop)
      rwa [one_mul] at h1
    have hle := polar_le (f t * y) a
    have heq := le_antisymm hle (show _ ≤ p from by
      by_contra hh; exact hq _ hmem (lt_of_le_not_ge hle hh))
    right
    unfold p
    rw [heq,polar_scale,mul_comm b a]
    exact hab
  have hx : polarIdeal (D := C) x ≤ p := by
    apply le_trans _ (polar_le y t)
    unfold y
    rw [← map_pow]
    exact polar_le x _
  have hd := h p hp (polar_height _ hp) (by
    rintro ⟨u,hu,hx'⟩
    exact hu (hx hx'))
  have htd := (polar_scale y d t).mpr (by
    rw [mul_comm]; exact (polar_scale y t d).mp hd)
  apply hne
  rw [Ideal.eq_top_iff_one,polar_scale,one_mul]
  exact hs htd

end RPH.LogForm
