module

public import RPH.LogRows
public import Mathlib.RingTheory.Ideal.Operations

@[expose] public section


/-! Monomial pullbacks follow from the support containment for the
boundary and primality of its local components. -/
noncomputable section
namespace RPH.LogForm

variable {C L β : Type} [CommRing C] [IsDomain C] [Field L] [Fintype β]

theorem Monomial.inv {O : Subring L} {d : β → L} {x : L} (h : Monomial O d x) :
    Monomial O d x⁻¹ := by
  obtain ⟨u,hu,hr,hi,e,rfl⟩ := h
  exact ⟨u⁻¹,inv_ne_zero hu,hi,by simpa, -e, by simp [Finset.prod_inv_distrib,mul_comm]⟩

variable (f : C →+* L) (hf : Function.Injective f) (d : β → C) (hd : ∀ b, Prime (d b))

include hf hd in
theorem supported_monomial {x : C} (hx : ∀ p : Ideal C, p.IsPrime → x ∈ p → ∏ b, d b ∈ p) :
    Monomial f.range (f ∘ d) (f x) := by
  classical
  have hr : (∏ b, d b) ∈ (Ideal.span {x}).radical := by
    rw [Ideal.radical_eq_sInf,Ideal.mem_sInf]
    rintro p ⟨hp,hq⟩
    exact hx p hq (hp (Ideal.subset_span (Set.mem_singleton x)))
  obtain ⟨n,hn⟩ := hr
  have hdiv := Ideal.mem_span_singleton.mp hn
  let good := fun z : C => ∀ a : C, a ∣ z → Monomial f.range (f ∘ d) (f a)
  let step := fun z : C => ∀ w, good w → good (z*w)
  have h1 : good 1 := by
    intro a ha
    obtain ⟨v,hv⟩ := ha
    have he : f a * f v = 1 := by rw [← map_mul,← hv,map_one]
    have ha' : f a ≠ 0 := left_ne_zero_of_mul_eq_one he
    exact ⟨f a,ha',⟨a,rfl⟩,⟨v,(inv_eq_of_mul_eq_one_right he).symm⟩,0,by simp⟩
  have hp (b : β) : step (d b) := by
    rintro w hw a ⟨y,hy⟩
    rcases (hd b).dvd_or_dvd (show d b ∣ a*y by rw [← hy]; exact dvd_mul_right _ _) with ha | ha
    · obtain ⟨z,rfl⟩ := ha
      rw [mul_assoc] at hy
      obtain ⟨u,hu,hu₁,hu₂,e,he⟩ := hw z ⟨y,mul_left_cancel₀ (hd b).ne_zero hy⟩
      refine ⟨u,hu,hu₁,hu₂,Pi.single b 1 + e,?_⟩
      have hn (i : β) : f (d i) ≠ 0 := (map_ne_zero_iff _ hf).mpr (hd i).ne_zero
      have he' : (∏ i, f (d i) ^ (Pi.single b 1 : β → ℤ) i) = f (d b) := by
        rw [Finset.prod_eq_single b]
        · simp
        · intro i _ hi; simp [hi]
        · simp
      rw [map_mul,he]
      simp only [Function.comp_apply,Pi.add_apply,zpow_add₀ (hn _),Finset.prod_mul_distrib,he']
      ring
    obtain ⟨z,rfl⟩ := ha
    rw [mul_left_comm a] at hy
    exact hw a ⟨z,mul_left_cancel₀ (hd b).ne_zero hy⟩
  have hu : step 1 := fun w hw => by simpa using hw
  have hm (x y : C) (hx : step x) (hy : step y) : step (x*y) := by
    intro w hw
    rw [mul_assoc]
    exact hx _ (hy _ hw)
  have hp' : step (∏ b, d b) := Finset.prod_induction _ _ hm hu (fun b _ => hp b)
  have hg (m : ℕ) : good ((∏ b, d b)^m) := by
    induction m with
    | zero => rwa [pow_zero]
    | succ m ih => rw [pow_succ']; exact hp' _ ih
  exact hg n _ hdiv

end RPH.LogForm
