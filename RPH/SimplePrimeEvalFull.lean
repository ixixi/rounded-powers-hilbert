module

public import RPH.SimplePrimeEvalClass
public import RPH.SimplePrimeEvalAffine

@[expose] public section


/-! For a full affine chart the power sum disappears from the substitution.
In particular the moving-polynomial asymptotics use the ordinary logarithm. -/
noncomputable section
open Filter NumberField RPH.Projection RPH.Parameters RPH.GenericBack RPH.GenericLaurent
open scoped Classical
namespace RPH.SimplePrime
variable {k p l c D : ℕ} {a : ℕ → Fin k → ℝ} {K : Type} [Field K] [NumberField K]
  {f : LocalFrame a K}

theorem substitution_full (hw : f.W c = ⊤) {E : Type} [Field E] (ρ : K →+* E)
    (b : Fin 0 → E) (F : Params k E) :
    substitution f (fullSplit hw) ρ b F = MvPolynomial.aeval (affineMon E f.s) F := by
  have hu (x : Fin k → K) : undo (fullSplit hw) (0,x) = x :=
    LinearEquiv.symm_apply_apply (LinearEquiv.ofBijective _ (fullSplit hw).pair) x
  have hx (i : Fin k) : GenericBack.coordinates f (fullSplit hw) ρ b i = affineMon E f.s i := by
    simp only [GenericBack.coordinates,recover,hu]
    simp [Pi.single_apply]
  induction F using MvPolynomial.induction_on with
  | C a => rw [substitution,MvPolynomial.eval₂Hom_C,MvPolynomial.aeval_C]
  | add u v hu hv => rw [map_add,map_add,hu,hv]
  | mul_X u i h =>
    rw [map_mul,map_mul,h,substitution,MvPolynomial.eval₂Hom_X',MvPolynomial.aeval_X,hx]

theorem PrimeBound.eval_class_full (H : PrimeBound f) (hpos : 0 < f.s) (hc : c < f.M)
    (hw : f.W c = ⊤) (z : ℕ → Fin k → ℤ)
    (he : Sublinear id (fun n => logErrorAt a n (z n)))
    (G : ℕ → MvPolynomial (Fin k) ℤ) (hd : ∀ n, (G n).totalDegree ≤ D)
    (hsq : ∀ n, Squarefree (MvPolynomial.map (algebraMap ℤ K) (G n)))
    (hx : ∀ i, Sublinear id (fun n => Real.log (max |((G n).coeff i : ℝ)| 1))) :
    let b n := MvPolynomial.eval (z (f.M*n+c)) (G (f.M*n+c))
    (∀ᶠ n in atTop, b n ≠ 0) ∧
    Sublinear id (fun n => logR1 (b n) - Real.log |(b n : ℝ)|) ∧
    Sublinear id (fun n => logsf (b n) - Real.log |(b n : ℝ)|) ∧
    Sublinear id (fun n => lograd (b n) - Real.log |(b n : ℝ)|) := by
  intro b
  apply refine_values b (fun n => Real.log |(b n : ℝ)|)
  intro m hm
  obtain ⟨r,hr',E,hE,hE',ρ,φ,hgen,hφ,hs,t,F,hF,ho⟩ :=
    prepare_family f (fullSplit hw) z G he hd hsq hx hm
  let _ := ρ.toAlgebra
  rw [substitution_full] at ho
  have hsq' := Disc.affine_squarefree f.s F hF
  have htime : StrictMono (fun n => f.M*(m ∘ r) n+c) :=
    fun _ _ h => Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left (hm (hr' h)) f.pos) _
  exact ⟨r,H.eval_all hpos hc (fullSplit hw) z (hm.comp hr') (he.restrict htime)
    φ hgen hφ hs _ hsq'.ne_zero hsq' (fun n => b (m (r n))) ho
    (theta_affine f (fullSplit hw) F)⟩

end RPH.SimplePrime
