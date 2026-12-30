module

public import RPH.BoxHalfFace

@[expose] public section


/-! §6.2. Cover the boundary by the signed strips and sum their fiber bounds. -/
noncomputable section
open RPH.Laurent RPH.Box
open scoped Classical
namespace RPH.BoxHalf
variable {s l L B q : ℕ}

theorem inner_subset (hs : 0 < s) (hL : 0 < L) (l B q : ℕ) :
    region s l L (B-q) ⊆ region s l L B := by
  intro x hx
  exact (region_eq hL hs _).mpr fun i =>
    ((region_eq hL hs x).mp hx i).trans (by omega)

/-- If q exceeds B, the smaller natural radius is truncated at zero. -/
theorem cover (hs : 0 < s) (hL : 0 < L) (l B q : ℕ) :
    region s l L B \ region s l L (B-q) ⊆ Finset.univ.biUnion (band (s := s) l L B q) := by
  intro x hx
  obtain ⟨h,h'⟩ := Finset.mem_sdiff.mp hx
  rw [region_eq hL hs] at h'
  obtain ⟨i,hi⟩ := not_forall.mp h'
  exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨h,by omega⟩⟩

theorem cover_eq (hs : 0 < s) (hL : 0 < L) (hq : q ≤ B) (l : ℕ) :
    region s l L B \ region s l L (B-q) = Finset.univ.biUnion (band (s := s) l L B q) := by
  apply Finset.Subset.antisymm (cover hs hL l B q)
  intro x hx
  obtain ⟨i,_,h⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨h',hi⟩ := Finset.mem_filter.mp h
  refine Finset.mem_sdiff.mpr ⟨h', fun h'' => ?_⟩
  have := (region_eq hL hs x).mp h'' i
  omega

theorem difference (hs : 0 < s) (hL : 0 < L) (l B q : ℕ) :
    (region s l L B).card - (region s l L (B-q)).card ≤ s * (2*q) * (2*B+1)^(s+l-1) := by
  rw [← Finset.card_sdiff_of_subset (inner_subset hs hL l B q)]
  refine (Finset.card_le_card (cover hs hL l B q)).trans (Finset.card_biUnion_le.trans ?_)
  calc
    _ ≤ ∑ _i : Face s, q * (2*B+1)^(s+l-1) := Finset.sum_le_sum fun i _ => card_band hL i l B q
    _ = _ := by
      rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_bool, mul_assoc, mul_assoc, mul_assoc]

theorem strip (hs : 0 < s) (hL : 0 < L) (l B q : ℕ) :
    (region s l L B).card ≤ (region s l L (B-q)).card + s * (2*q) * (2*B+1)^(s+l-1) :=
  Nat.sub_le_iff_le_add'.mp (difference hs hL l B q)

theorem band_zero (hs : 0 < s) (hL : 0 < L) (i : Face s) (l B : ℕ) :
    band l L B 0 i = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨h,h'⟩ := Finset.mem_filter.mp hx
  have := (region_eq hL hs x).mp h i
  omega

theorem card_no_affine (s L B : ℕ) : (region s 0 L B).card = (2*B+1)^s := by
  have h : degrees 0 L B = {0} := by
    ext I
    have : I = 0 := Subsingleton.elim _ _
    rw [this]
    simp [degrees,mem_nats,deg]
  rw [card_region, h, Finset.sum_singleton]
  simp [deg]

theorem line_difference (L : ℕ) (hq : q ≤ B) :
    (region 1 0 L B).card - (region 1 0 L (B-q)).card = 2*q := by
  rw [card_no_affine, card_no_affine, pow_one, pow_one]
  omega

end RPH.BoxHalf
