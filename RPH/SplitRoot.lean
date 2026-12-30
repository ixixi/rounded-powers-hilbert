module

public import RPH.SplitDescent

@[expose] public section


/-! A coordinate projection of a product decomposition gives an embedding
of the function field. It is unnecessary for the chosen root to be
integral over the entire Laurent ring. -/
noncomputable section
open scoped Classical
open RPH.Series RPH.Laurent Polynomial
namespace RPH.Splitting

theorem injective_integral {R A T : Type} [CommRing R] [Nontrivial R] [CommRing A] [IsDomain A]
    [Algebra R A] [Module.Finite R A] [CommRing T] (f : A →+* T)
    (hi : Function.Injective (f.comp (algebraMap R A))) : Function.Injective f := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  by_contra h
  obtain ⟨r,hr,y,hy⟩ := (Algebra.IsIntegral.isIntegral (R := R) x).isAlgebraic.exists_nonzero_dvd
    (mem_nonZeroDivisors_of_ne_zero h)
  exact hr (hi (by rw [map_zero,RingHom.comp_apply,hy,map_mul,hx,zero_mul]))

variable {s l n : ℕ} {E F ι : Type} [Field E] [Field F]

theorem fraction_embedding (j : E →+* F) (hn : 0 < n)
    (Ω : Type) [Field Ω] [Algebra (RingOf E s l) Ω] [Algebra (TorusField E s l) Ω]
    [IsScalarTower (RingOf E s l) (TorusField E s l) Ω] [FiniteDimensional (TorusField E s l) Ω]
    [Module.Finite (RingOf E s l) (integralClosure (RingOf E s l) Ω)]
    (h : Trivial (integralClosure (RingOf E s l) Ω) (power s l j n) ι) :
    ∃ g : Ω →+* Ambient F s l, g.comp (algebraMap (TorusField E s l) Ω) = substitution s l j hn := by
  let A := RingOf E s l
  let T := TorusField E s l
  let B := integralClosure A Ω
  have : IsFractionRing B Ω := IsIntegralClosure.isFractionRing_of_finite_extension A T Ω _
  have hi : Function.Injective (algebraMap A Ω) := by
    rw [IsScalarTower.algebraMap_eq A T Ω]
    exact (algebraMap T Ω).injective.comp (IsFractionRing.injective A T)
  have hi' : Function.Injective (algebraMap A B) := by
    intro a b hab
    apply hi
    rw [IsScalarTower.algebraMap_apply A B Ω,IsScalarTower.algebraMap_apply A B Ω,hab]
  obtain ⟨i⟩ := trivial_nonempty (power s l j n) (power_injective s l j hn) hi' h
  obtain ⟨f,hf⟩ := trivial_section (power s l j n) h i
  have hif : Function.Injective f := injective_integral (R := A) f
    (by rw [hf]; exact power_injective s l j hn)
  let g : Ω →+* Ambient F s l := IsFractionRing.lift (g := (generic F s l).comp f)
    ((generic_injective F s l).comp hif)
  refine ⟨g,?_⟩
  apply IsLocalization.ringHom_ext (nonZeroDivisors A)
  apply RingHom.ext
  intro x
  change g (algebraMap T Ω (algebraMap A T x)) = substitution s l j hn (torusIn x)
  rw [substitution_apply,← IsScalarTower.algebraMap_apply,IsScalarTower.algebraMap_apply A B Ω]
  exact (IsFractionRing.lift_algebraMap _ _).trans (congrArg (generic F s l)
    (DFunLike.congr_fun hf x))

theorem root_of_trivial (j : E →+* F) (hn : 0 < n)
    {Q : (TorusField E s l)[X]} (hi : Irreducible Q) (hc : EtaleCover Q)
    (h : let _ := ((AdjoinRoot.of Q).comp (algebraMap (RingOf E s l) _)).toAlgebra
         Trivial (integralClosure (RingOf E s l) (AdjoinRoot Q)) (power s l j n) ι) :
    ∃ w, Q.eval₂ (substitution s l j hn) w = 0 := by
  let A := RingOf E s l
  let T := TorusField E s l
  let Ω := AdjoinRoot Q
  let _ : Fact (Irreducible Q) := ⟨hi⟩
  let _ : Algebra A Ω := ((AdjoinRoot.of Q).comp (algebraMap A T)).toAlgebra
  have ht := IsScalarTower.of_algebraMap_eq' (R := A) (S := T) (A := Ω) rfl
  have : FiniteDimensional T Ω := Module.Finite.of_basis (AdjoinRoot.powerBasis hi.ne_zero).basis
  have : Module.Finite A (integralClosure A Ω) := hc.1
  obtain ⟨g,hg⟩ := fraction_embedding j hn Ω h
  refine ⟨g (AdjoinRoot.root Q),?_⟩
  change g.comp (AdjoinRoot.of Q) = _ at hg
  rw [← hg,← Polynomial.hom_eval₂,AdjoinRoot.eval₂_root,map_zero]

end RPH.Splitting
