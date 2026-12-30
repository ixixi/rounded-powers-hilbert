module

public import RPH.TraceExpression

@[expose] public section


/-! The same integral template produces the trace polynomial for every
admissible input of the specified degree and rank. -/
noncomputable section
open Polynomial Module
open scoped Classical
namespace RPH.Trace
open Conjugate Bounds
variable {k D d r : ℕ} {K L E : Type} [Field K] [NumberField K]
    [Field L] [CharZero L] [Field E] [CharZero E]

abbrev Slots (k r : ℕ) := Fin r × Option (Index k)

def rename (k r : ℕ) (i : Fin r) : ZPoly (Index k) →+* ZPoly (Slots k r) :=
  (MvPolynomial.rename fun a => (i,some a)).toRingHom

def traceTemplate (k D d r : ℕ) : Template k (Slots k r) :=
  expression d (fun i : Fin r => (input k D).map (MvPolynomial.map (rename k r i)))
    (fun i => MvPolynomial.C (MvPolynomial.X (i,none)))

def arguments (F : Family k K) (c : K) (s : Fin r → Emb K E) (i : Slots k r) : E :=
  s i.1 (i.2.elim c (coordinates F))

def conjugateFamily (F : Family k K) (c : K) (s : Fin r → Emb K E) : Family k E :=
  expression F.natDegree (fun i => F.map (MvPolynomial.map (s i).toRingHom))
    (fun i => MvPolynomial.C (s i c))

theorem rename_at (F : Family k K) (c : K) (s : Fin r → Emb K E) (i : Fin r) :
    (ev (arguments F c s)).comp (rename k r i) = (s i).toRingHom.comp (ev (coordinates F)) := by
  apply MvPolynomial.ringHom_ext'
  · exact Subsingleton.elim _ _
  intro a
  simp [ev,rename,arguments]

theorem template_at {F : Family k K} (hd : totalDegree F ≤ D) (c : K) (s : Fin r → Emb K E) :
    applyAt (traceTemplate k D F.natDegree r) (arguments F c s) = conjugateFamily F c s := by
  rw [applyAt,traceTemplate,expression_map,conjugateFamily]
  congr 1
  · funext i
    rw [Polynomial.map_map]
    have hm : (MvPolynomial.map (ev (arguments F c s))).comp
        (MvPolynomial.map (σ := Fin k) (rename k r i)) =
        (MvPolynomial.map (s i).toRingHom).comp (MvPolynomial.map (ev (coordinates F))) := by
      apply MvPolynomial.ringHom_ext
      · intro a
        simp only [RingHom.comp_apply,MvPolynomial.map_C]
        exact congrArg MvPolynomial.C (DFunLike.congr_fun (rename_at F c s i) a)
      intro a
      simp
    rw [hm,← Polynomial.map_map,show
      (input k D).map (MvPolynomial.map (ev (coordinates F))) = F from apply_input F hd]
  funext i
  simp [arguments,ev]

theorem conjugate_map (F : Family k K) (c : K) (s : Fin r → Emb K E)
    (w : Fin k → L) (φ : E →ₐ[ℚ] L) :
    (conjugateFamily F c s).map (MvPolynomial.eval₂Hom φ.toRingHom w) =
      expression F.natDegree (fun i => F.map (evaluate w (φ.comp (s i)))) (fun i => φ (s i c)) := by
  rw [conjugateFamily,expression_map]
  congr 1
  · funext i
    rw [Polynomial.map_map]
    congr 1
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [evaluate]
    intro j
    simp [evaluate]
  funext i
  simp

theorem map_coefficients (F : Family k K) (c : K) (s : Fin r → Emb K E) (φ : E →ₐ[ℚ] L) :
    (conjugateFamily F c s).map (MvPolynomial.map φ.toRingHom) =
      conjugateFamily F c (fun i => φ.comp (s i)) := by
  rw [conjugateFamily,expression_map,conjugateFamily]
  congr 1
  · funext i
    rw [Polynomial.map_map]
    congr 1
    apply MvPolynomial.ringHom_ext
    · intro a
      simp
    intro j
    simp
  funext i
  simp

theorem model_identity {F : Family k K} (hm : F.Monic) (hs : (generic F).Separable)
    {c : K} {Q : Family k ℚ} (hq : Model F c Q) :
    ∃ s : Fin (finrank ℚ K) → Emb K ℂ,
      conjugateFamily F c s = Q.map (MvPolynomial.map (algebraMap ℚ ℂ)) := by
  let A := algebraicClosure ℚ (Ω k K)
  let φ : A →ₐ[ℚ] Ω k K := A.val
  let e : Fin (finrank ℚ K) ≃ Emb K (Ω k K) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin];exact (AlgHom.card ℚ K (Ω k K)).symm)
  let s (i : Fin (finrank ℚ K)) : Emb K A :=
    (e i).codRestrict A.toSubalgebra (fun a => mem_algebraicClosure_iff.mpr
      ((Algebra.IsIntegral.isIntegral (R := ℚ) a).map (e i) |>.isAlgebraic))
  have he : (fun i => φ.comp (s i)) = ⇑e := by
    funext i
    ext a
    rfl
  let ψ := MvPolynomial.eval₂Hom φ.toRingHom (indets k K)
  have hj : Function.Injective ψ :=
    algebraicIndependent_iff_injective_aeval.mp ((indets_independent k K).extendScalars A)
  obtain ⟨ht,hq'⟩ := hq.2.2.2.2
  have hφ : ψ.comp (MvPolynomial.map (algebraMap ℚ A)) = rationalInclusion k K := by
    apply MvPolynomial.ringHom_ext'
    · exact Subsingleton.elim _ _
    intro i
    simp [ψ,rationalInclusion,indets]
  have hA : conjugateFamily F c s = Q.map (MvPolynomial.map (algebraMap ℚ A)) := by
    apply Polynomial.map_injective ψ hj
    rw [Polynomial.map_map,hφ,hq',← tuple_eval hm (separable_at hs) e c]
    exact (conjugate_map F c s (indets k K) φ).trans (by rw [← he];rfl)
  let τ : A →ₐ[ℚ] ℂ := IsAlgClosed.lift
  refine ⟨fun i => τ.comp (s i),?_⟩
  rw [← map_coefficients,hA,Polynomial.map_map]
  congr 1
  apply MvPolynomial.ringHom_ext'
  · exact Subsingleton.elim _ _
  intro i
  simp

end RPH.Trace
