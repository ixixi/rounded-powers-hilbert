import RPH.PointExtension

/-! Ramification is excluded for arbitrary finite field extensions.
No rationality condition is needed on the parameter values. -/
noncomputable section
open Filter Polynomial RPH.Projection RPH.Moving RPH.Parameters RPH.GenericGerms
open RPH.GenericLaurent RPH.GenericIndependence RPH.Laurent RPH.Box
open RPH.ModelHeight RPH.VojtaUse RPH.Series
open scoped Classical
namespace RPH.Main
variable {k p l c : ℕ} {a : Fin k → ℝ} {K E : Type} [Field K] [NumberField K] [Field E]
  (f : Frame a K) (P : Split (f.W c) p l)

include P in
theorem rank_zero (hs : f.s = 0) :
    f.W c = ⊥ ∧ l = 0 ∧ Nonempty (RingOf E f.s l ≃ₐ[E] E) := by
  have h (i : Fin k) : f.b i ^ f.M = 1 := by
    obtain ⟨u,_,hu⟩ := f.covers 1 i
    have h0 : Multiplicative.ofAdd u = 1 := by
      apply Multiplicative.toAdd.injective
      funext j
      exact (j.isLt.not_ge (by omega)).elim
    rw [h0,map_one] at hu
    exact hu.symm
  have z (x : K) (v : Place K) (hv : grows f.incl v x) : chart f.b f.M c v x = 0 := by
    cases v with
    | inr w => rfl
    | inl σ =>
      funext i
      have hh : σ x ≠ 1 := by
        intro e
        simp [grows,e] at hv
      simp [chart,h,hh]
  have hw : f.W c = ⊥ := by
    apply bot_unique
    apply Submodule.span_le.mpr
    rintro y ⟨x,v,w,hv,hw,rfl⟩
    simp [z x v hv,z x w hw]
  have hl : l = 0 := by
    by_contra hl
    obtain ⟨x,hx⟩ := P.restrict.surjective 1
    have hx' : x = 0 := Subtype.ext (show (x : Fin k → K) ∈ (⊥ : Submodule K (Fin k → K))
      from hw ▸ x.2)
    rw [hx',map_zero] at hx
    exact zero_ne_one (congrFun hx ⟨0,Nat.pos_of_ne_zero hl⟩ : (0:K) = 1)
  refine ⟨hw,hl,?_⟩
  rw [hs,hl]
  have : Subsingleton (Exponent 0 0) :=
    ⟨fun a b => ofLex.injective (Prod.ext (ofLex.injective (funext (fun i => i.elim0)))
      (ofLex.injective (funext (fun i => i.elim0))))⟩
  exact ⟨AddMonoidAlgebra.uniqueAlgEquiv E (Exponent 0 0)⟩

variable (hp : BranchPurity) (hs : OAI.NumberTheory.Vojta.Setup)
  (hv : Truncated) (hr : LogForm.RegularFactorial)
include hp hs hv hr
variable (hc : c < f.M) (z : ℕ → Fin k → ℤ) (m : ℕ → ℕ) (hm : StrictMono m)
  (he : Sublinear (fun n => f.M*m n+c)
    (fun n => logError a (f.M*m n+c) (z (f.M*m n+c))))
  (ρ : K →+* E) (φ : E →+* Sequences K)
  (hg : FiniteParameters ρ) (hcφ : ∀ x, φ (ρ x) = emit K (fun _ => x)) (hφ : SmallMap m φ)
include hc hm he hg hcφ hφ
local notation "R₀" => RingOf E f.s l
local notation "T₀" => TorusField E f.s l
variable (Ω : Type) [Field Ω] [Algebra (RingOf E f.s l) Ω] [Algebra (TorusField E f.s l) Ω]
  [IsScalarTower (RingOf E f.s l) (TorusField E f.s l) Ω] [FiniteDimensional (TorusField E f.s l) Ω]

set_option maxHeartbeats 1000000 in
theorem etale (τ : Ω →+* Sequences K)
    (hτ : ∀ x, τ (algebraMap R₀ Ω x) = observe f φ P z m x) :
    Module.Finite R₀ (integralClosure R₀ Ω) ∧ Algebra.Etale R₀ (integralClosure R₀ Ω) := by
  let _ := ρ.toAlgebra
  have : CharZero E := charZero_of_injective_ringHom ρ.injective
  let _ := ((algebraMap T₀ Ω).comp (algebraMap E T₀)).toAlgebra
  have ht := IsScalarTower.of_algebraMap_eq' (R := E) (S := T₀) (A := Ω) rfl
  refine ⟨LaurentNormal.finite_closure Ω,?_⟩
  refine branch_criterion f P (Specialization.fixed K) φ hcφ hm hφ z he ?_ τ hτ
    (purity_of_branch hp _ l E Ω) (pole_bound_of_divisors f hs hv hp hr c hc p l P z m hm he
      E ρ φ hg hcφ hφ Ω τ hτ)
  intro x hx
  rw [← hτ, IsScalarTower.algebraMap_apply R₀ T₀ Ω]
  exact ((isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (IsFractionRing.injective R₀ T₀)).mpr hx)).map
    (algebraMap T₀ Ω)).map τ

variable {B A : Type} [CommRing B] [IsDomain B] [CommRing A]
  [Algebra B (TorusField E f.s l)] [IsFractionRing B (TorusField E f.s l)]
  [Algebra B A] [Algebra B Ω] [Algebra A Ω] [IsFractionRing A Ω] [IsScalarTower B A Ω]
  [IsScalarTower B (TorusField E f.s l) Ω]

set_option maxHeartbeats 950000 in
theorem etale_of_points (x : ℕ → A →+* K)
    (hu : ∀ v, v ≠ 0 → IsUnit (observe f φ P z m v))
    (h : ∀ b : B, emit K (fun n => x n (algebraMap B A b)) =
      Series.observed _ hu (algebraMap B T₀ b)) :
    Module.Finite R₀ (integralClosure R₀ Ω) ∧ Algebra.Etale R₀ (integralClosure R₀ Ω) := by
  obtain ⟨τ,_,hτ⟩ := extension (Ω := Ω) x (Series.observed _ hu) h
  apply etale f P hp hs hv hr hc z m hm he ρ φ hg hcφ hφ Ω τ
  intro v
  rw [IsScalarTower.algebraMap_apply R₀ T₀ Ω, ← RingHom.comp_apply, hτ]
  rw [Series.observed,IsLocalization.lift_eq]

end RPH.Main
