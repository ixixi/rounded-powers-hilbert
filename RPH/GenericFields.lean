module

public import RPH.GenericBack
public import RPH.ConstantMove
public import Mathlib.Algebra.MvPolynomial.Funext

@[expose] public section


/-! The affine reconstruction is dominant at the generic torus point.
Only dominance at the first power is used here. -/
noncomputable section
open NumberField Filter Module RPH.Projection RPH.Parameters RPH.Laurent
open RPH.GenericGerms RPH.GenericBounds RPH.GenericObservations RPH.GenericLaurent
open RPH.GenericBack Cardinal
open scoped Classical
namespace RPH.GenericFields
variable {k p l c s : ℕ} {K E R D : Type} [Field K] [Field E] [CommRing R] [CommRing D]

theorem extend [Countable K] [Countable E] (ρ : K →+* E) (σ : K →+* ℂ) :
    ∃ τ : E →+* ℂ, ∀ x : K, τ (ρ x) = σ x := by
  let _ := ρ.toAlgebra
  let _ := σ.toAlgebra
  obtain ⟨u,hu⟩ := exists_isTranscendenceBasis K E
  obtain ⟨v,hv⟩ := exists_isTranscendenceBasis K ℂ
  have hc : ℵ₀ < #ℂ := by rw [mk_complex]; exact aleph0_lt_continuum
  have he := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt'
    _ hv mk_le_aleph0 hc
  have hle : #u ≤ #v := mk_le_aleph0.trans ((hc.trans_eq he).le)
  obtain ⟨j⟩ := (show Nonempty (u ↪ v) from hle)
  let A := Algebra.adjoin K (Set.range ((↑) : u → E))
  let B := Algebra.adjoin K (Set.range (((↑) : v → ℂ) ∘ j))
  let e : A ≃ₐ[K] B := hu.1.aevalEquiv.symm.trans ((hv.1.comp j j.injective).aevalEquiv)
  let g : A →ₐ[K] ℂ := B.val.comp e.toAlgHom
  let _ := g.toRingHom.toAlgebra
  have hg : Function.Injective g := Subtype.val_injective.comp e.injective
  let _ : Module.IsTorsionFree A ℂ := Module.IsTorsionFree.comap g
    (fun r hr => isRegular_iff_ne_zero.mpr ((map_ne_zero_iff g hg).mpr
      (isRegular_iff_ne_zero.mp hr))) (fun _ _ => rfl)
  let _ : Algebra.IsAlgebraic A E := hu.isAlgebraic
  let τ : E →ₐ[A] ℂ := IsAlgClosed.lift
  refine ⟨τ.toRingHom,fun x => ?_⟩
  exact (τ.commutes (algebraMap K A x)).trans (g.commutes x)

def variableMon (s : ℕ) (i : Fin s) : Functions s ℂ :=
  algebraMap (Params s ℂ) _ (MvPolynomial.X i)

def formalT (u : Fin s → ℤ) := ∏ i, variableMon s i ^ u i

theorem formal_one (s : ℕ) : formalT (0 : Fin s → ℤ) = 1 := by simp [formalT]

theorem formal_mul (u v : Fin s → ℤ) : formalT (u+v) = formalT u * formalT v := by
  have h (i : Fin s) : variableMon s i ≠ 0 := (map_ne_zero_iff _
    (IsFractionRing.injective (Params s ℂ) (Functions s ℂ))).mpr (MvPolynomial.X_ne_zero _)
  simp only [formalT,Pi.add_apply,zpow_add₀ (h _),Finset.prod_mul_distrib]

variable [NumberField K] {a : ℕ → Fin k → ℝ} (f : LocalFrame a K)

def complexEval (τ : E →+* ℂ) (w : Fin l → ℂ) : RingOf E f.s l →+* Functions f.s ℂ :=
  evalRing ((algebraMap ℂ _).comp τ) formalT ((algebraMap ℂ _) ∘ w) (formal_one _) formal_mul

theorem complex_projected (P : Split (f.W c) p l) (ρ : K →+* E)
    (τ : E →+* ℂ) (hτ : ∀ x, τ (ρ x) = f.incl x) (w : Fin l → ℂ) (i : Fin p) :
    complexEval f τ w (projected f P ρ i) = f.pullback P.π c 1 i := by
  simp only [complexEval,projected,map_sum,map_mul,eval_constant,eval_torus,
    RingHom.comp_apply,hτ,LocalFrame.pullback,pow_one,formalT,variableMon]

def symbolic (P : Split (f.W c) p l) (τ : E →+* ℂ) (b : Fin p → E) (w : Fin k → K) :
    Fin k → Params p ℂ :=
  recover P (MvPolynomial.C.comp f.incl.toRingHom)
    (fun j => MvPolynomial.X j + MvPolynomial.C (τ (b j)))
    (fun j => MvPolynomial.C (f.incl (w (P.pick j))))

theorem symbolic_eval (P : Split (f.W c) p l) (τ : E →+* ℂ)
    (b : Fin p → E) (w : Fin k → K) (i : Fin k) :
    MvPolynomial.eval (fun j => f.incl (P.π w j) - τ (b j)) (symbolic f P τ b w i) =
      f.incl (w i) := by
  simpa only [symbolic,recover,map_add,map_mul,map_sum,MvPolynomial.eval_C,
    MvPolynomial.eval_X,RingHom.comp_apply,Function.comp_apply,sub_add_cancel]
    using! recover_apply P f.incl.toRingHom w i

theorem symbolic_generic (P : Split (f.W c) p l) (ρ : K →+* E)
    (τ : E →+* ℂ) (hτ : ∀ x, τ (ρ x) = f.incl x)
    (b : Fin p → E) (w : Fin k → K) (i : Fin k) :
    MvPolynomial.aeval (f.pullback P.π c 1) (symbolic f P τ b w i) =
      complexEval f τ (fun j => f.incl (w (P.pick j))) (coordinates f P ρ b i) := by
  have hc (a) (z : Fin l → ℂ) : complexEval f τ z (algebraMap E _ a) =
      algebraMap ℂ _ (τ a) := eval_constant _ _ _ _ _ _
  have hz (z : Fin l → ℂ) (j) : complexEval f τ z (affineMon E f.s j) =
      algebraMap ℂ _ (z j) := eval_affine _ _ _ _ _ _
  simp only [symbolic,GenericBack.coordinates,recover,map_add,map_mul,map_sum,MvPolynomial.aeval_C,
    MvPolynomial.aeval_X,RingHom.comp_apply,complex_projected f P ρ τ hτ,hc,hz,hτ]
  rfl

theorem injective_aux (P : Split (f.W c) p l) (ρ : K →+* E)
    (τ : E →+* ℂ) (hτ : ∀ x, τ (ρ x) = f.incl x) (b : Fin p → E)
    (h : AlgebraicIndependent ℂ (f.pullback P.π c 1)) :
    Function.Injective (substitution f P ρ b) := by
  let σ := f.incl.toRingHom
  let T : Fin k → Set ℂ := fun _ => Set.range σ
  have hT (i) : (T i).Infinite := Set.infinite_range_of_injective σ.injective
  intro F G e
  apply MvPolynomial.map_injective τ τ.injective
  apply MvPolynomial.funext_set T hT
  intro x hx
  choose w hw using fun i => (show ∃ a, σ a = x i from hx i (Set.mem_univ i))
  let A : Params k E →+* Params p ℂ :=
    MvPolynomial.eval₂Hom (MvPolynomial.C.comp τ) (symbolic f P τ b w)
  let D := (MvPolynomial.aeval (f.pullback P.π c 1) (R := ℂ)).toRingHom
  let ψ := complexEval f τ (fun j => f.incl (w (P.pick j)))
  have hd : D.comp A = ψ.comp (substitution f P ρ b) := by
    apply MvPolynomial.ringHom_ext
    · intro e
      rw [RingHom.comp_apply,RingHom.comp_apply]
      change MvPolynomial.aeval (f.pullback P.π c 1) (A (MvPolynomial.C e)) = _
      rw [show A (MvPolynomial.C e) = MvPolynomial.C (τ e) from
        MvPolynomial.eval₂Hom_C _ _ _,MvPolynomial.aeval_C,substitution,MvPolynomial.eval₂Hom_C]
      symm; exact eval_constant _ _ _ _ _ _
    · intro i
      rw [RingHom.comp_apply,RingHom.comp_apply]
      simp only [A,substitution,MvPolynomial.eval₂Hom_X']
      exact symbolic_generic f P ρ τ hτ b w i
  have he : A F = A G := by
    apply algebraicIndependent_iff_injective_aeval.mp h
    exact (DFunLike.congr_fun hd F).trans ((congrArg ψ e).trans (DFunLike.congr_fun hd G).symm)
  let Y := fun j => f.incl (P.π w j) - τ (b j)
  have hp : (MvPolynomial.eval Y).comp A = (MvPolynomial.eval x).comp (MvPolynomial.map τ) := by
    apply MvPolynomial.ringHom_ext
    · intro e
      simp [A]
    · intro i
      simp only [RingHom.comp_apply,A,MvPolynomial.eval₂Hom_X',MvPolynomial.map_X,
        MvPolynomial.eval_X,Y,symbolic_eval]
      exact hw i
  exact (DFunLike.congr_fun hp F).symm.trans
    ((congrArg (MvPolynomial.eval Y) he).trans (DFunLike.congr_fun hp G))

theorem injective [Countable E] (P : Split (f.W c) p l) (ρ : K →+* E)
    (b : Fin p → E) (h : f.GoodAt c) : Function.Injective (substitution f P ρ b) := by
  let _ : Countable K := Finsupp.Countable.of_moduleFinite (R := ℚ)
  obtain ⟨τ,hτ⟩ := extend ρ f.incl.toRingHom
  exact injective_aux f P ρ τ hτ b (h _ _ P.onto P.rational P.kernel 1 le_rfl).1

end RPH.GenericFields

