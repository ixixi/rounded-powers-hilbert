module

public import RPH.SimplePrimeEval
public import RPH.GenericDominance
public import Mathlib.Algebra.MvPolynomial.Nilpotent

@[expose] public section


/-! Specialization of a putative repeated factor, keeping the polynomial
variables formal. No extension of the coefficient field is needed. -/
noncomputable section
open Filter RPH.Parameters RPH.GenericGerms RPH.Series RPH.Bounds
open scoped Classical
namespace RPH.SimplePrime
variable {k D : ℕ} {K E : Type} [Field K] [Field E]

theorem mv_unit (φ : E →+* Sequences K) {P : Params k E} {p : ℕ → Params k K}
    (h : mv k φ P = ↑p) (hu : ∀ᶠ n in atTop, IsUnit (p n)) : IsUnit P := by
  apply MvPolynomial.isUnit_iff.mpr
  constructor
  · apply isUnit_iff_ne_zero.mpr
    intro h0
    have hh := mv_coeff φ P 0
    rw [h,h0,map_zero,Germ.map_coe] at hh
    obtain ⟨n,hn,hz⟩ := (hu.and (Germ.coe_eq.mp hh)).exists
    exact (MvPolynomial.isUnit_iff.mp hn).1.ne_zero hz
  intro i hi
  rw [isNilpotent_iff_eq_zero]
  apply φ.injective
  rw [map_zero,← mv_coeff,h,Germ.map_coe]
  exact Germ.coe_eq.mpr (hu.mono fun n hn =>
    isNilpotent_iff_eq_zero.mp ((MvPolynomial.isUnit_iff.mp hn).2 i hi))

theorem mv_squarefree (φ : E →+* Sequences K) {F : Params k E} {G : ℕ → Params k K}
    (h : mv k φ F = ↑G) (hs : ∀ᶠ n in atTop, Squarefree (G n)) : Squarefree F := by
  rintro P ⟨Q,hQ⟩
  obtain ⟨p,hp⟩ : ∃ p : ℕ → Params k K, mv k φ P = ↑p :=
    Germ.inductionOn (mv k φ P) fun p => ⟨p,rfl⟩
  obtain ⟨q,hq⟩ : ∃ q : ℕ → Params k K, mv k φ Q = ↑q :=
    Germ.inductionOn (mv k φ Q) fun q => ⟨q,rfl⟩
  rw [hQ,map_mul,map_mul,hp,hq] at h
  apply mv_unit φ hp
  filter_upwards [hs,Germ.coe_eq.mp h] with n hn he
  exact hn (p n) ⟨q n,he.symm⟩

theorem mv_from_box (φ : E →+* Sequences K) (G : ℕ → Params k K)
    (hd : ∀ n, (G n).support ⊆ box k D) (x : ↥(box k D) → E)
    (hx : ∀ i, φ (x i) = emit K (fun n => (G n).coeff i.val)) :
    ∃ F : Params k E, mv k φ F = ↑G := by
  let U : MvPolynomial (Fin k) (ZPoly ↥(box k D)) :=
    ∑ i : ↥(box k D), MvPolynomial.monomial i.val (MvPolynomial.X i)
  let y (n : ℕ) (i : ↥(box k D)) := (G n).coeff i.val
  have hu (n : ℕ) : MvPolynomial.map (Bounds.ev (y n)) U = G n := by
    simp only [U,map_sum,MvPolynomial.map_monomial,Bounds.ev,MvPolynomial.eval₂Hom_X',y]
    erw [Finset.sum_attach (box k D) (fun i => MvPolynomial.monomial i ((G n).coeff i))]
    rw [← Finset.sum_subset (hd n) (fun i _ hi => by
      simp [MvPolynomial.notMem_support_iff.mp hi])]
    exact (G n).as_sum.symm
  refine ⟨MvPolynomial.map (Bounds.ev x) U,?_⟩
  rw [pol_germ φ (y := y) hx]
  simp only [hu]

end RPH.SimplePrime
