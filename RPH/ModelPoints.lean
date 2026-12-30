module

public import RPH.GenericGerms
public import Mathlib.RingTheory.FinitePresentation

@[expose] public section


/-! Passing from a field of germs to points on an arbitrary affine model.
The defining ideal has a finite generating set. We specialize that set
simultaneously and spread the resulting homomorphisms over the finitely
many discarded indices by repeating one point. -/
noncomputable section
open Filter MvPolynomial RPH.GenericGerms RPH.Parameters
open scoped Classical
namespace RPH.Model
variable {K A L : Type} [Field K] [CommRing A] [Algebra K A]

theorem polynomial {d : ℕ} (φ : Params d K →+* Sequences K)
    (hc : ∀ c, φ (C c) = emit K (fun _ => c)) :
    ∃ v : ℕ → Fin d → K, ∀ P, emit K (fun n => eval (v n) P) = φ P := by
  obtain ⟨G,hG⟩ := lift_exists K
  let v (n : ℕ) (i : Fin d) := G (φ (X i)) n
  let e : Params d K →+* ℕ → K := RingHom.pi (fun n => eval (v n))
  have h : (emit K).comp e = φ := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change emit K (fun n => eval (v n) (C c)) = _
      simp only [eval_C,hc]
    · intro i
      change emit K (fun n => eval (v n) (X i)) = _
      simp only [eval_X]
      exact hG _
  exact ⟨v,fun P => DFunLike.congr_fun h P⟩

theorem representatives [Algebra.FiniteType K A] (φ : A →+* Sequences K)
    (hc : ∀ c, φ (algebraMap K A c) = emit K (fun _ => c)) :
    ∃ p : ℕ → A →ₐ[K] K, ∀ a, emit K (fun n => p n a) = φ a := by
  obtain ⟨d,F,hF⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType K A)
  let f := F.toRingHom
  have hconst (c) : f (C c) = algebraMap K A c := F.commutes c
  obtain ⟨v,hv⟩ := polynomial (φ.comp f) (fun c => by rw [RingHom.comp_apply,hconst,hc])
  obtain ⟨s,hs⟩ := Ideal.fg_of_isNoetherianRing (RingHom.ker f)
  have he : ∀ᶠ n in atTop, ∀ P ∈ s, eval (v n) P = (0 : K) := by
    apply (eventually_all_finite s.finite_toSet).mpr
    intro P hP
    have hz : f P = 0 := by
      rw [← RingHom.mem_ker,← hs]
      exact Ideal.subset_span hP
    exact emit_eq.mp ((hv P).trans (by rw [RingHom.comp_apply,hz,map_zero]; rfl))
  have hp : ∀ᶠ n in atTop, ∃ p : A →ₐ[K] K, ∀ P, p (f P) = eval (v n) P := by
    filter_upwards [he] with n hn
    have hsub : RingHom.ker f ≤ RingHom.ker (eval (v n)) := by
      rw [← hs,Ideal.span_le]
      exact fun P hP => hn P hP
    let g := RingHom.liftOfSurjective f hF ⟨eval (v n),hsub⟩
    have hg (P) : g (f P) = eval (v n) P := RingHom.liftOfSurjective_comp_apply _ _ _ _
    refine ⟨⟨g,fun c => ?_⟩,hg⟩
    change g (algebraMap K A c) = c
    rw [← hconst,hg,eval_C]
  obtain ⟨n,p,_⟩ := hp.exists
  have hall (n : ℕ) : ∃ q : A →ₐ[K] K,
      (∃ r : A →ₐ[K] K, ∀ P, r (f P) = eval (v n) P) → ∀ P, q (f P) = eval (v n) P := by
    by_cases h : ∃ r : A →ₐ[K] K, ∀ P, r (f P) = eval (v n) P
    · exact ⟨h.choose,fun _ => h.choose_spec⟩
    · exact ⟨p,fun h' => (h h').elim⟩
  choose u hu using hall
  refine ⟨u,?_⟩
  intro a
  obtain ⟨P,rfl⟩ := hF a
  refine Eq.trans ?_ (hv P)
  apply emit_eq.mpr
  filter_upwards [hp] with n hn
  exact hu n hn P

theorem generic [Field L] [Algebra.FiniteType K A] (i : A →+* L)
    (hi : Function.Injective i) (τ : L →+* Sequences K)
    (hc : ∀ c, τ (i (algebraMap K A c)) = emit K (fun _ => c)) :
    ∃ p : ℕ → A →ₐ[K] K, (∀ a, emit K (fun n => p n a) = τ (i a)) ∧
      ∀ a : A, a ≠ 0 → ∀ᶠ n in atTop, p n a ≠ 0 := by
  obtain ⟨p,hp⟩ := representatives (τ.comp i) hc
  refine ⟨p,hp,fun a ha => unit_nonzero ?_⟩
  rw [hp,RingHom.comp_apply]
  exact (isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ hi).mpr ha)).map _

end RPH.Model
