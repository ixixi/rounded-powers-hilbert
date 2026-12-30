module

public import RPH.Main

@[expose] public section


/-! The threshold in terms of the roots of the minimal polynomial
in the complex plane, independently of any chosen frame. -/
noncomputable section
open Polynomial RPH.Edge RPH.Covers RPH.Series RPH.VojtaUse
open scoped Classical
namespace RPH.Main
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {s : K →ₐ[ℚ] ℂ} {x : K} {a : ℝ}

def Pisot (a : ℝ) : Prop :=
  1 < a ∧ IsIntegral ℤ a ∧ ∀ z ∈ (minpoly ℚ a).rootSet ℂ, z ≠ a → ‖z‖ < 1

def Salem (a : ℝ) : Prop :=
  1 < a ∧ IsIntegral ℤ a ∧ (∀ z ∈ (minpoly ℚ a).rootSet ℂ, z ≠ a → ‖z‖ ≤ 1) ∧
    ∃ z ∈ (minpoly ℚ a).rootSet ℂ, ‖z‖ = 1

def threshold_rank (a : ℝ) : ℕ :=
  let d := (minpoly ℚ a).natDegree
  if Salem a then d / 2 else if IsIntegral ℤ a⁻¹ then d - 1 else d

def below (a : ℝ) (k : ℕ) : Prop :=
  ∀ h, IsLeast {n : ℕ | 0 < n ∧ (Pisot (a^n) ∨ Salem (a^n))} h → k < threshold_rank (a^h)

theorem all_roots (he : s x = a) {z : ℂ} :
    z ∈ (minpoly ℚ a).rootSet ℂ ↔ ∃ σ : K ≃ₐ[ℚ] K, s (σ x) = z := by
  rw [← lift_minpoly he]
  have h : ((minpoly ℚ x).map (algebraMap ℚ K)).Splits := Normal.splits inferInstance _
  rw [← h.image_rootSet s]
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨σ,e⟩ := conjugate x ⟨y,hy⟩
    exact ⟨σ,congrArg s e.symm⟩
  · rintro ⟨σ,rfl⟩
    exact ⟨_,rootSet_mapsTo σ.toAlgHom (principal x).property,rfl⟩

theorem types (he : s x = a) (ha : 1 < a) :
    (Pisot a ↔ IsIntegral ℤ x ∧ Small s x ∧ ¬ Edge.Circle s x) ∧
    (Salem a ↔ IsIntegral ℤ x ∧ Small s x ∧ Edge.Circle s x) := by
  have hx := lift_norm he ha
  have hsmall : (∀ z ∈ (minpoly ℚ a).rootSet ℂ, z ≠ a → ‖z‖ ≤ 1) ↔ Small s x := by
    simp only [all_roots he,← he]
    constructor
    · exact fun h σ hs => h _ ⟨σ,rfl⟩ (fun h => hs (s.injective h))
    · rintro h _ ⟨σ,rfl⟩ hn
      exact h σ (mt (congrArg s) hn)
  constructor
  · rw [Pisot,and_iff_right ha,← lift_integral he]
    refine and_congr_right fun _ => ⟨fun h => ⟨hsmall.mp (fun z hz hn => (h z hz hn).le),?_⟩,?_⟩
    · rintro ⟨σ,hσ⟩
      have ne : s (σ x) ≠ a := fun e => hx.ne (hσ.symm.trans (congrArg norm (e.trans he.symm)))
      exact (h _ ((all_roots he).mpr ⟨σ,rfl⟩) ne).ne hσ
    · rintro ⟨hs,hc⟩ z hz hn
      refine (hsmall.mpr hs z hz hn).lt_of_ne ?_
      obtain ⟨σ,rfl⟩ := (all_roots he).mp hz
      exact fun e => hc ⟨σ,e⟩
  · rw [Salem,and_iff_right ha,← lift_integral he,hsmall]
    simp only [all_roots he,Edge.Circle]
    refine and_congr_right fun _ => and_congr_right fun _ => ⟨?_,?_⟩
    · rintro ⟨_,⟨σ,rfl⟩,h⟩
      exact ⟨σ,h⟩
    · rintro ⟨σ,h⟩
      exact ⟨_,⟨σ,rfl⟩,h⟩

theorem threshold_iff (he : s x = a) (ha : 1 < a) (k : ℕ) :
    below a k ↔ BelowThreshold s x k := by
  have eq : {n : ℕ | 0 < n ∧ (Pisot (a^n) ∨ Salem (a^n))} = {n | Exceptional s x n} := by
    ext n
    simp only [Set.mem_ofPred_eq,Exceptional]
    refine and_congr_right fun hn => ?_
    rw [(types (lift_pow he n) (one_lt_pow₀ ha hn.ne')).1,
      (types (lift_pow he n) (one_lt_pow₀ ha hn.ne')).2]
    unfold Edge.Small
    tauto
  unfold below BelowThreshold
  rw [eq]
  refine forall_congr' fun h => forall_congr' fun hh => ?_
  obtain ⟨hn,hi,hs⟩ := hh.1
  have e := lift_pow he h
  have es := (types e (one_lt_pow₀ ha hn.ne')).2
  rw [and_iff_right hi, and_iff_right (show Small s (x^h) from hs)] at es
  have ei : s (x^h)⁻¹ = ((a^h)⁻¹ : ℝ) := by rw [map_inv₀,e,Complex.ofReal_inv]
  unfold threshold_rank conjugateRank
  rw [lift_minpoly e, lift_integral ei]
  simp only [es,Edge.Circle]

theorem real_threshold (hp : BranchPurity) (hc : Splitting.Comparison)
    (hs : OAI.NumberTheory.Vojta.Setup) (hv : Truncated) (hr : LogForm.RegularFactorial)
    {X : ℝ} {k : ℕ} (hX : 1 < X) (ha : IsAlgebraic ℚ X) (hk : 0 < k)
    (u : ℕ → Fin k → ℤ) (hu : BoundedRounding (consecutive X k) u) :
    (below X k ↔ UH ℚ u) ∧ (UH ℚ u ↔ AllUH u) ∧ (AllUH u ↔ Uniform (consecutive X k)) := by
  obtain ⟨L,_,_,f,x,he,_,H⟩ := threshold hp hc hs hv hr hX ha hk
  let _ := f.galois
  rw [threshold_iff he hX]
  exact H u hu

end RPH.Main
