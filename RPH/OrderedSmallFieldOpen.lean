module

public import RPH.OrderedSmallFieldEquation

@[expose] public section


/-! Compare the open over the field of definition with both the geometric
generic fibre and its chosen complex realization. -/
noncomputable section
namespace RPH.Ordered.SmallField
open Geometric Polynomial
variable {d s : ℕ} {S K : Type} [Field S] [Field K]

def Comparison (hd : d ≤ s) (j : Params d ℂ →+* S) (u : K →+* S) (σ : S →+* ℂ)
    (b : Bool) (P : (Params s ℂ)[X]) (Q : (Residual d s K)[X]) : Prop :=
  let V := Q.map (MvPolynomial.map (σ.comp u))
  let r := avoid b Q
  Q.map (MvPolynomial.map u) = P.map (freeze hd j) ∧
  V = (P.map (freeze hd j)).map (MvPolynomial.map σ) ∧
  r ≠ 0 ∧ IsUnit (algebraMap _ (Away r) r) ∧
  OpenChange u r (freeze hd j (avoid b P)) ∧
  OpenChange (σ.comp u) r (avoid b V) ∧
  OpenChange σ (freeze hd j (avoid b P)) (avoid b V)

theorem compare_open (hd : d ≤ s) (j : Params d ℂ →+* S)
    (hj : letI := j.toAlgebra; Algebra.IsAlgebraic (Params d ℂ) S)
    (p : Params s ℂ →+* ℂ) (hp : Function.Injective p)
    (σ : S →+* ℂ) (he : p.comp (first hd) = σ.comp j) (u : K →+* S)
    (b : Bool) {P : (Params s ℂ)[X]} {Q : (Residual d s K)[X]}
    (hP : P.Monic) (hQ : Q.Monic) (hr : avoid b P ≠ 0)
    (hq : Q.map (MvPolynomial.map u) = P.map (freeze hd j)) :
    Comparison hd j u σ b P Q := by
  obtain ⟨f,_,hf,_,_⟩ := residual_embedding hd j hj p hp σ he
  have ht : freeze hd j (avoid b P) ≠ 0 := by
    intro h
    have hz : p (avoid b P) = 0 := by rw [← hf,RingHom.comp_apply,h,map_zero]
    exact hr ((map_eq_zero_iff p hp).mp hz)
  have hm : MvPolynomial.map u (avoid b Q) = freeze hd j (avoid b P) := by
    rw [avoid_map hQ, hq, avoid_map hP]
  have hn : avoid b Q ≠ 0 := fun h => ht (by rw [← hm,h,map_zero])
  have hv : Q.map (MvPolynomial.map (σ.comp u)) = (P.map (freeze hd j)).map (MvPolynomial.map σ) := by
    rw [← hq,Polynomial.map_map]
    exact congrArg (Polynomial.map · Q) (RingHom.ext fun t => (MvPolynomial.map_map u σ t).symm)
  refine ⟨hq,hv,hn,IsLocalization.Away.algebraMap_isUnit _,open_change u hn hm,
    open_change _ hn (avoid_map hQ _ _),open_change _ ht ?_⟩
  rw [hv,avoid_map hP,avoid_map (hP.map _)]

theorem agrees_at_point (hd : d ≤ s) (j : Params d ℂ →+* S)
    (hj : letI := j.toAlgebra; Algebra.IsAlgebraic (Params d ℂ) S)
    (p : Params s ℂ →+* ℂ) (hp : Function.Injective p)
    (σ : S →+* ℂ) (he : p.comp (first hd) = σ.comp j) (P : (Params s ℂ)[X]) :
    let x := fun i : Tail d s => p (MvPolynomial.X i.val)
    ((P.map (freeze hd j)).map (MvPolynomial.map σ)).map
      (MvPolynomial.eval₂Hom (RingHom.id ℂ) x) = P.map p := by
  intro x
  obtain ⟨q,_,hq,hc,hx⟩ := residual_embedding hd j hj p hp σ he
  have hv : (MvPolynomial.eval₂Hom (RingHom.id ℂ) x).comp (MvPolynomial.map σ) = q := by
    apply MvPolynomial.ringHom_ext
    · intro r
      rw [RingHom.comp_apply, MvPolynomial.map_C,MvPolynomial.eval₂Hom_C]
      exact (DFunLike.congr_fun hc r).symm
    intro i
    rw [RingHom.comp_apply,MvPolynomial.map_X,MvPolynomial.eval₂Hom_X']
    exact (hx i).symm
  rw [Polynomial.map_map,hv,Polynomial.map_map,hq]

end RPH.Ordered.SmallField
