module

public import RPH.FreeClosureProductAction
public import RPH.FreeClosurePair

@[expose] public section


/-! All three relative algebraic closure tests, with their transfers to
the corresponding power sums. -/
noncomputable section
open scoped Classical
namespace RPH.FreeClosure
open Coordinate ClosedFibres Newton

attribute [local instance 2000] chartAlgebra

variable {s d N : ℕ}

theorem product_map (s N : ℕ) (ρ : ℂˣ) :
    emb s ∘ prodVars s N ρ = StandardSums.product s N ↑(ρ ^ N) := by
  rw [prodVars,powered_map,lifted,fill_map]
  funext i
  cases i with
  | inl i =>
    change (↑(push (emb s) (Y i) ^ N) : F s) = coord i ^ N
    rw [Units.val_pow_eq_pow_val,push_val,emb_Y]
  | inr u =>
    change (↑((cunit (F s) ρ / ∏ i, push (emb s) (Y i)) ^ N) : F s) =
      algebraMap ℂ (F s) ↑(ρ ^ N) / ∏ i, coord i ^ N
    rw [div_pow,← map_pow,Finset.prod_pow,Units.val_div_eq_div_val,cunit_val]
    congr 1
    rw [Units.val_pow_eq_pow_val]
    congr 1
    change Units.coeHom (F s) (∏ i, push (emb s) (Y i)) = _
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro k _
    exact emb_Y k

theorem product_lift (hd : d ≤ s+1) (hn : 0 < N) (ρ : ℂˣ) :
    Closed (first d (E (StandardSums.product (s+2) N ↑(ρ ^ N)))) := by
  have := normal (s+2)
  let w := StandardSums.product (s+2) N ↑(ρ ^ N)
  refine torus_descent (R := A (s+2)) (d := d) (s := s+2) (by omega)
    (prodVars (s+2) N ρ) w (product_map _ _ _)
    (Dominance.dom_product hn le_rfl _) ?_ ?_
  · intro j
    by_cases hj : j.val < s+2
    · exact IntermediateField.subset_adjoin _ _ ⟨⟨j.val,hj⟩,rfl⟩
    have hc : Fintype.card (Index (s+2)) = s+2+1 := by simp [Index]
    have h := j.isLt
    have he : j.val+1 = Fintype.card (Index (s+2)) := by omega
    rw [he,Dominance.top_coefficient]
    unfold w
    rw [Dominance.product_coefficient]
    exact IntermediateField.algebraMap_mem _ _
  · intro p hp K _ _ f g π h
    exact product_transitive hd hn ρ p hp f g π h

theorem fixed_product (s d N : ℕ) (hd : d < s) (hn : 0 < N) : FixedProductCase s d N := by
  by_cases hd' : d = 0
  · subst d
    exact (product_iff hd.le hn).mp (ClosedFibres.empty s N).2.1
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ s)
  intro c hc
  obtain ⟨ρ,hρ⟩ := unit_root hn (Units.mk0 c hc)
  have he : (↑(ρ ^ N) : ℂ) = c := by rw [hρ]; rfl
  rw [← he]
  exact product_lift (by omega) hn ρ

theorem regular_product (hd : d < s) (hn : 0 < N) (c : ℂ) (hc : c ≠ 0) :
    RegularMap (Survivors.sums d (StandardSums.product s N c)) :=
  (Newton.regular_iff _ _).mpr (((product_iff hd.le hn).mpr (fixed_product s d N hd hn)) c hc)

theorem regular_pair (hd : d < s) (hn : 0 < N) :
    RegularMap (first d (Reciprocal.pair (StandardSums.free s N))) :=
  (Reciprocal.regular_iff _ (fun i => pow_ne_zero N (coord_ne i)) _).mpr
    ((reciprocal_iff hd.le hn).mpr (pair s d N hd hn))

theorem remaining : ClosedFibres.Remaining :=
  fun s d N _ hd hn => ⟨free s d N hd hn,fixed_product s d N hd hn,pair s d N hd hn⟩

theorem tests : LatticeCases.Tests := remaining_iff.mp remaining

end RPH.FreeClosure
