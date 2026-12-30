module

public import RPH.FreeClosureProductSpec

@[expose] public section


/-! Dominance when a chosen twisted interchange fixes the lifts. -/
noncomputable section
open scoped Classical
open Finset
namespace RPH.FreeClosure
open Coordinate Dominance Newton

variable {s d N : ℕ} {I : Type} [Fintype I]

theorem prescribed_product {R : Type} [CommRing R] [Algebra ℂ R]
    (ρ : ℂˣ) (N : ℕ) (v : I → Rˣ) (hv : ∏ k, v k = cunit R ρ) :
    ∏ k, powered N v k = algebraMap ℂ R ((ρ ^ N : ℂˣ) : ℂ) := by
  change ∏ k, Units.coeHom R (v k ^ N) = _
  rw [← map_prod (Units.coeHom R),Finset.prod_pow,hv,← map_pow]
  rfl

theorem fixed_indep (hd : d ≤ s) (hn : 0 < N) (hc : Fintype.card I = s+2)
    (ρ : ℂˣ) (y : I → (F s)ˣ) (hy : ∏ i, y i = cunit _ ρ) (hcov : ∀ k, ∃ i, y i = yc k)
    (a : ℂˣ) (ha : a ^ N = 1) {i j : I} (hij : i ≠ j) (he : y i = cunit _ a * y j) :
    AlgebraicIndependent ℂ (topE d (powered N y)) := by
  let w := powered N y
  let T := coeffs s w
  let L := (algebraicClosure T (F s)).restrictScalars ℂ
  have hp := prescribed_product ρ N y hy
  have hw : w i = w j := by
    simp only [w,powered,he,mul_pow,← map_pow,ha,map_one,one_mul]
  have ht := linear_of_collision w hc (ρ ^ N).ne_zero hp hij hw
  refine first_independent w ?_ hd
  intro k
  obtain ⟨l,hl⟩ := hcov k
  have hwl : IsAlgebraic L (w l) := by
    apply algebraic
    intro r
    by_cases hr : r.val < s
    · exact (algebraicClosure T (F s)).algebraMap_mem
        (⟨E w (r.val+1),IntermediateField.subset_adjoin _ _ ⟨⟨r.val,hr⟩,rfl⟩⟩ : T)
    have hr' := r.isLt
    by_cases hr₁ : r.val = s
    · rw [hr₁]
      exact mem_algebraicClosure_iff.mpr ht
    rw [show r.val+1 = Fintype.card I by omega,top_coefficient]
    change ∏ l, powered N y l ∈ L
    rw [hp]
    exact L.algebraMap_mem _
  change IsAlgebraic (algebraicClosure T (F s)) (powered N y l) at hwl
  rw [powered,hl,Units.val_pow_eq_pow_val] at hwl
  exact (IsIntegral.of_pow hn (hwl.restrictScalars T).isIntegral).isAlgebraic

theorem twist_chart (hd : d ≤ s+1) (hn : 0 < N)
    (ρ a : ℂˣ) (ha : a ^ N = 1) (i j : Index (s+2)) (hij : i ≠ j) :
    ∃ y : Index (s+2) → (F (s+1))ˣ, (∏ k, y k = cunit _ ρ) ∧ y i = cunit _ a * y j ∧
      AlgebraicIndependent ℂ (topE d (powered N y)) := by
  let z : Fin (s+2) → (F (s+1))ˣ :=
    Fin.snoc (@yc (s+1)) (cunit _ a * yc 0)
  let u := fill ρ z
  let b : Index (s+2) := .inl (Fin.last (s+1))
  let c : Index (s+2) := .inl (Fin.castSucc 0)
  have hbc : b ≠ c := by simp [b,c]
  obtain ⟨π,hπ,hπ'⟩ := send_pair i j b c hij hbc
  have hp : ∏ k, (u ∘ π) k = cunit _ ρ := (Equiv.prod_comp π u).trans (fill_product _ _)
  have he : (u ∘ π) i = cunit _ a * (u ∘ π) j := by
    simp [hπ,hπ',u,fill,z,b,c]
  refine ⟨u ∘ π,hp,he,fixed_indep hd hn (by simp [Index]) ρ _ hp ?_ a ha hij he⟩
  intro k
  refine ⟨π.symm (.inl (Fin.castSucc k)),?_⟩
  simp [u,fill,z]

end RPH.FreeClosure
