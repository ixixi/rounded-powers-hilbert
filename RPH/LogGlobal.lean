module

public import RPH.LogPole
public import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian

@[expose] public section


/-! A common pole bound across finitely many normal affine charts.
A section chosen for a vertical prime contributes its equation in every
chart, and no section is needed when the base is a point. -/
noncomputable section
open RPH.DivisorOrder
namespace RPH.LogForm
variable {L B : Type} [Field L]

theorem finite_poles (C : Type) [CommRing C] [IsDomain C] [IsNoetherianRing C]
    [Algebra C L] [IsFractionRing C L] (x : L) :
    {p : Ideal C | p.IsPrime ∧ p.height = 1 ∧ ¬LocalFraction p x}.Finite := by
  obtain ⟨a,b,hb,he⟩ := IsFractionRing.div_surjective C x
  apply (Ideal.finite_minimalPrimes_of_isNoetherianRing C (Ideal.span {b})).subset
  rintro p ⟨hp,hh,hx⟩
  have h : b ∈ p := by
    by_contra h
    apply hx
    refine ⟨b,h,a,?_⟩
    rw [← he,mul_comm,div_mul_cancel₀]
    exact IsFractionRing.to_map_eq_zero_iff.not.mpr (nonZeroDivisors.ne_zero hb)
  apply Ideal.mem_minimalPrimes_of_height_le (p.span_singleton_le_iff_mem.mpr h)
  rw [hh]
  exact Ideal.one_le_height_span_singleton_of_mem_nonZeroDivisors hb

variable {I : Type} [Fintype I] (C : I → Type) [∀ i, CommRing (C i)]
    [∀ i, IsDomain (C i)] [∀ i, IsNoetherianRing (C i)] [∀ i, IsIntegrallyClosed (C i)]
    [∀ i, Algebra (C i) L] [∀ i, IsFractionRing (C i) L]

/-- The factors are the equations of E₀, D, and a family of pullbacks
of effective hypersurfaces on the base. Only finitely many of these
hypersurfaces are selected. Their product to power m cuts out A₁. -/
theorem global_pole_bound (x : L) (E D : ∀ i, C i) (A : ∀ i, B → C i)
    (h : ∀ i (p : Ideal (C i)), p.IsPrime → p.height = 1 → ¬LocalFraction p x →
      E i ∉ p → D i ∉ p → ∃ b, A i b ∈ p) :
    ∃ (s : Finset B) (m : ℕ), ∀ i,
      let f := algebraMap (C i) L
      x * (f (E i)) ^ m * f ((∏ b ∈ s, A i b) ^ m) * (f (D i)) ^ m ∈ f.range := by
  classical
  let poles (i) := {p : Ideal (C i) | (p.IsPrime ∧ p.height = 1 ∧ ¬LocalFraction p x) ∧
    E i ∉ p ∧ D i ∉ p}
  have hf (i) : (poles i).Finite := (finite_poles (C i) x).subset (fun _ hp => hp.1)
  have pick (i) (p : poles i) : ∃ b, A i b ∈ p.val :=
    h i p.val p.prop.1.1 p.prop.1.2.1 p.prop.1.2.2 p.prop.2.1 p.prop.2.2
  choose w hw using pick
  let T i := ((hf i).toFinset.attach.image fun a => w i ⟨a.val,(hf i).mem_toFinset.mp a.prop⟩)
  let S := Finset.univ.biUnion T
  let F := fun i => E i * (∏ b ∈ S, A i b) * D i
  have clear (i) : ∃ n : ℕ, algebraMap (C i) L (F i) ^ n * x ∈ (algebraMap (C i) L).range := by
    apply clear_poles
    intro p hp hh hx
    by_cases he : E i ∈ p
    · exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ he)
    by_cases hd : D i ∈ p
    · exact Ideal.mul_mem_left _ _ hd
    let z : poles i := ⟨p,⟨hp,hh,hx⟩,he,hd⟩
    have hz : w i z ∈ S := by
      apply Finset.mem_biUnion.mpr
      refine ⟨i,Finset.mem_univ _,Finset.mem_image.mpr ?_⟩
      exact ⟨⟨p,(hf i).mem_toFinset.mpr z.prop⟩,Finset.mem_attach ..,rfl⟩
    apply Ideal.mul_mem_right _ _
    apply Ideal.mul_mem_left _ _
    exact hp.prod_mem_iff.mpr ⟨w i z,hz,hw i z⟩
  choose n hn using clear
  let m := Finset.univ.sup n
  refine ⟨S,m,?_⟩
  intro i
  let f := algebraMap (C i) L
  have hle : n i ≤ m := Finset.le_sup (f := n) (Finset.mem_univ _)
  have hm : f (F i) ^ m * x ∈ f.range := by
    rw [← Nat.sub_add_cancel hle,pow_add,mul_assoc]
    exact f.range.mul_mem (f.range.pow_mem ⟨_,rfl⟩ _) (hn i)
  simp only [F,map_mul,mul_pow] at hm
  change x * f (E i) ^ m * f ((∏ b ∈ S, A i b) ^ m) * f (D i) ^ m ∈ f.range
  rw [map_pow]
  convert hm using 1
  ring

end RPH.LogForm
