module

public import RPH.LocalPower
public import RPH.RootLink

@[expose] public section


/-! Rational nonvanishing from the genericity of the integer points
together with the scalar coefficients. No exclusion of roots is used. -/
noncomputable section
open Filter Polynomial Height
open scoped Classical Topology
namespace RPH.Factor
open Parameters GenericGerms Series Bounds
variable {k D : ℕ} {a : Fin k → ℝ} {K : Type} [Field K] [NumberField K]

def RationalNonzero (a : Fin k → ℝ) : Prop :=
  ∀ D : ℕ, 1 ≤ D → ∃ η : ℝ, 0 < η ∧ ∀ᶠ m : ℕ in atTop,
    ∀ (z : Fin k → ℤ) (Q : Params k ℚ), Q.totalDegree ≤ D → Q ≠ 0 →
      logError a m z + polyHeight (C Q) ≤ η*m →
        MvPolynomial.eval (fun i => (z i : ℚ)) Q ≠ 0

theorem model_nonzero {E : Type} [Field E] {φ : E →+* Sequences ℚ}
    {z : ℕ → Fin k → ℤ} (hz : dominates φ z)
    {F : Family k E} {Q : ℕ → Params k ℚ}
    (h : represents φ F (fun n => C (Q n))) (hn : ∀ n, Q n ≠ 0) :
    ∀ᶠ n in atTop, MvPolynomial.eval (fun i => (z n i : ℚ)) (Q n) ≠ 0 := by
  have hc : mv k φ (F.coeff 0) = ↑Q := by
    rw [← poly_coeff,show poly (mv k φ) F = ↑(fun n => C (Q n)) from h,Germ.map_coe]
    exact Germ.coe_eq.mpr (Eventually.of_forall fun n => coeff_C_zero)
  have hp : F.coeff 0 ≠ 0 := by
    intro h0
    rw [h0,map_zero] at hc
    obtain ⟨n,he⟩ := (show (0 : ℕ → Params k ℚ) =ᶠ[atTop] Q from Germ.coe_eq.mp hc).exists
    exact hn n he.symm
  have hu := hz ⟨F.coeff 0,mem_nonZeroDivisors_iff_ne_zero.mpr hp⟩
  rw [zEval,RingHom.comp_apply] at hu
  dsimp only at hu
  rw [hc] at hu
  exact unit_nonzero hu

theorem nonzero_subsequence {f : Frame a K} (hcap : Captures f.localFrame)
    {m : ℕ → ℕ} {z : ℕ → Fin k → ℤ} {Q : ℕ → Params k ℚ}
    (hm : StrictMono m) (he : Sublinear m (fun n => logError a (m n) (z n)))
    (hD : ∀ n, totalDegree (C (Q n)) ≤ D) (hn : ∀ n, Q n ≠ 0)
    (hh : ∀ i, Sublinear m (fun n => logHeight₁ (coordinates (C (Q n)) i))) :
    ∃ t : ℕ → ℕ, StrictMono t ∧ ∀ᶠ n in atTop,
      MvPolynomial.eval (fun i => (z (t n) i : ℚ)) (Q (t n)) ≠ 0 := by
  obtain ⟨c,hc,u,r,hu,hr,ht⟩ := select_residue hm f.pos
  let w := z ∘ Function.invFun m
  have hw (n) : w (f.M*u n+c) = z (r n) := by
    rw [← congrFun ht n]
    exact congrArg z (Function.leftInverse_invFun hm.injective _)
  have herr := he.restrict hr
  change Sublinear (m ∘ r) (fun n => logError a ((m ∘ r) n) (z (r n))) at herr
  rw [ht] at herr
  let x (n : ℕ) (i : ↥(terms k D)) := algebraMap ℚ K (coordinates (C (Q (r n))) i.val)
  have hsmall (i : ↥(terms k D)) : Sublinear u (fun n => logHeight₁ (x n i)) := by
    have hr' := (hh i.val).restrict hr
    rw [ht] at hr'
    have hb := Small.rescale f.pos hu.tendsto_atTop (fun _ => Parameters.log_nonneg _) hr'
    exact ((hb.add hb).const_mul (Module.finrank ℚ K)).mono
      (fun _ => Parameters.log_nonneg _) (fun _ => rat_bound K _)
  obtain ⟨s,hs,L,_,ρ,hρ,hx⟩ := hcap c hc u w hu
    (by change Sublinear (fun n => f.M*u n+c) (fun n => logError a (f.M*u n+c) (w (f.M*u n+c))); simp_rw [hw];exact herr) _ x hsmall
  change dominates ρ (fun n => w (f.M*u (s n)+c)) at hρ
  simp_rw [hw] at hρ
  obtain ⟨E,_,φ,hφ,F,hF⟩ := rational_model ρ (fun n => C (Q (r (s n))))
    (fun _ => hD _) (z ∘ (r ∘ s)) hρ hx
  exact ⟨r ∘ s,hr.comp hs,model_nonzero (Q := Q ∘ (r ∘ s)) hφ hF (fun _ => hn _)⟩

end RPH.Factor
