module

public import RPH.GroupIntegral
public import RPH.JointAction

@[expose] public section


/-! The orderings satisfying the weighted equations form a coset
of the simultaneous Galois image. -/
noncomputable section
open Polynomial Equiv RPH.Ordering RPH.Joint
open scoped Classical
namespace RPH.GroupComparison
variable {J : Type} [Fintype J] {P : J → ℂ[X][X]}

abbrev Rows (P : J → ℂ[X][X]) := Σ i, RootSpace (genericLine (P i))
abbrev Actions (P : J → ℂ[X][X]) := (i : J) → Perm (RootSpace (genericLine (P i)))

def entries (h : ∀ i, (P i).Monic) (j : Rows P) : A :=
  integralRoot (h j.1) j.2

def values (e : ∀ i, RootSpace (genericLine (P i)) → ℂ) (q : Actions P) (j : Rows P) : ℂ :=
  e j.1 (q j.1 j.2)

theorem coset (h : ∀ i, (P i).Monic) {t : ℂ} {φ : A →+* ℂ}
    (hφ : φ.comp (algebraMap ℂ[X] A) = evalRingHom t)
    (e : ∀ i, RootSpace (genericLine (P i)) → ℂ) (hi : ∀ i, Function.Injective (e i))
    (p : Actions P) (hp : ∀ i x, e i (p i x) = φ (integralRoot (h i) x))
    (q : Actions P) :
    test (entries h) (evalRingHom t) (values e q) ↔
      ∃ σ, q = p * blocks (fun i => genericLine (P i)) σ := by
  rw [← hφ]
  have ha (σ : Absolute T) (i : J) (x : RootSpace (genericLine (P i))) :
      act σ (integralRoot (h i) x) = integralRoot (h i) (rootAction _ σ x) := Subtype.ext rfl
  constructor
  · intro ht
    have hy (j : Rows P) : ∃ k, values e q j = φ (entries h k) := by
      refine ⟨⟨j.1,(p j.1).symm (q j.1 j.2)⟩,?_⟩
      simp only [values,entries,← hp,Equiv.apply_symm_apply]
    obtain ⟨σ,hσ⟩ := test_conjugate φ (entries h)
      (fun σ j => ⟨⟨j.1,rootAction _ σ j.2⟩,ha σ j.1 j.2⟩) (values e q) hy ht
    · refine ⟨σ,funext fun i => Equiv.ext fun x => hi i ?_⟩
      have hr := (hσ ⟨i,x⟩).symm
      change e i (q i x) = φ (act σ (integralRoot (h i) x)) at hr
      rw [ha,← hp] at hr
      exact hr
  rintro ⟨σ,rfl⟩
  have hg : (φ.comp (act σ)).comp (algebraMap ℂ[X] A) = φ.comp (algebraMap ℂ[X] A) := by
    apply RingHom.ext
    intro x
    apply congrArg φ
    apply Subtype.ext
    exact σ.commutes (algebraMap ℂ[X] T x)
  have hv : values e (p * blocks (fun i => genericLine (P i)) σ) =
      (φ.comp (act σ)) ∘ entries h := by
    funext j
    exact (hp _ _).trans (congrArg φ (ha σ j.1 j.2).symm)
  rw [← hg,hv]
  exact test_eval _ _

end RPH.GroupComparison
