module

public import RPH.LogGlobal
public import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian

@[expose] public section


noncomputable section
open RPH.DivisorOrder
open RPH.LogForm
namespace RPH.SimplePrime
variable {L B : Type} [Field L]

variable {I : Type} [Fintype I] (C : I → Type) [∀ i, CommRing (C i)]
    [∀ i, IsDomain (C i)] [∀ i, IsNoetherianRing (C i)] [∀ i, IsIntegrallyClosed (C i)]
    [∀ i, Algebra (C i) L] [∀ i, IsFractionRing (C i) L]

/-- The factors are the equations of E₀, D, and a family of pullbacks
of effective hypersurfaces on the base. Only finitely many of these
hypersurfaces are selected. Their product to power m cuts out A₁. -/
theorem varying_pole_bound (x : I → L) (E D : ∀ i, C i) (A : ∀ i, B → C i)
    (h : ∀ i (p : Ideal (C i)), p.IsPrime → p.height = 1 → ¬LocalFraction p (x i) →
      E i ∉ p → D i ∉ p → ∃ b, A i b ∈ p) :
    ∃ (s : Finset B) (m : ℕ), ∀ i,
      let f := algebraMap (C i) L
      x i * (f (E i)) ^ m * f ((∏ b ∈ s, A i b) ^ m) * (f (D i)) ^ m ∈ f.range := by
  classical
  let poles (i) := {p : Ideal (C i) | (p.IsPrime ∧ p.height = 1 ∧ ¬LocalFraction p (x i)) ∧
    E i ∉ p ∧ D i ∉ p}
  have hf (i) : (poles i).Finite := (finite_poles (C i) (x i)).subset (fun _ hp => hp.1)
  have pick (i) (p : poles i) : ∃ b, A i b ∈ p.val :=
    h i p.val p.prop.1.1 p.prop.1.2.1 p.prop.1.2.2 p.prop.2.1 p.prop.2.2
  choose w hw using pick
  let T i := ((hf i).toFinset.attach.image fun a => w i ⟨a.val,(hf i).mem_toFinset.mp a.prop⟩)
  let S := Finset.univ.biUnion T
  let F := fun i => E i * (∏ b ∈ S, A i b) * D i
  have clear (i) : ∃ n : ℕ, algebraMap (C i) L (F i) ^ n * x i ∈ (algebraMap (C i) L).range := by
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
  have hm : f (F i) ^ m * x i ∈ f.range := by
    rw [← Nat.sub_add_cancel hle,pow_add,mul_assoc]
    exact f.range.mul_mem (f.range.pow_mem ⟨_,rfl⟩ _) (hn i)
  simp only [F,map_mul,mul_pow] at hm
  change x i * f (E i) ^ m * f ((∏ b ∈ S, A i b) ^ m) * f (D i) ^ m ∈ f.range
  rw [map_pow]
  convert hm using 1
  ring

theorem local_mul {A : Type} [CommRing A] [Algebra A L]
    {p : Ideal A} {x : L} (hx : LocalFraction p x) (d : A) :
    LocalFraction p (x * algebraMap A L d) := by
  obtain ⟨b,hb,a,ha⟩ := hx
  exact ⟨b,hb,a*d,by rw [← mul_assoc,ha,map_mul]⟩

end RPH.SimplePrime
