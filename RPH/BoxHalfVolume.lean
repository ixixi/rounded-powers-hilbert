module

public import RPH.BoxWidth

@[expose] public section


/-! §6.2. The half-width subregion and the containing coordinate box. -/
noncomputable section
open RPH.Laurent RPH.Box
open scoped Classical
namespace RPH.BoxHalf
variable {s l L B : ℕ}

/-- Half the budget for the common affine term and half for each torus coordinate. -/
def half (s l L B : ℕ) : Finset (Exponent s l) :=
  ((ints s (B / 2)) ×ˢ (degrees l L (B / 2))).image fun z => point z.1 z.2

theorem mem_half (hL : 0 < L) (x : Exponent s l) :
    x ∈ half s l L B ↔ (∀ j, 2 * |tor x j| ≤ (B : ℤ)) ∧ 2 * (L * deg (aff x)) ≤ B := by
  rw [half, Finset.mem_image]
  constructor
  · rintro ⟨⟨u,I⟩,h,rfl⟩
    obtain ⟨hu,hI⟩ := Finset.mem_product.mp h
    change (∀ j, 2 * |u j| ≤ (B : ℤ)) ∧ 2 * (L * deg I) ≤ B
    constructor
    · intro j
      have := (mem_ints u _).mp hu j
      omega
    · have := (mem_degrees hL I).mp hI
      omega
  · rintro ⟨hu,hI⟩
    refine ⟨(tor x, aff x), Finset.mem_product.mpr ⟨?_,?_⟩, point_eq x⟩
    · apply (mem_ints (tor x) _).mpr
      intro j
      have := hu j
      omega
    · apply (mem_degrees hL (aff x)).mpr
      omega

theorem card_half (s l L B : ℕ) :
    (half s l L B).card = (2 * (B / 2) + 1)^s * (degrees l L (B / 2)).card := by
  rw [half, Finset.card_image_of_injective, Finset.card_product, card_ints]
  exact fun _ _ h => Prod.ext (congrArg tor h) (congrArg aff h)

theorem half_subset (s l L B : ℕ) : half s l L B ⊆ region s l L B := by
  intro x hx
  obtain ⟨⟨u,I⟩,h,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨hu,hI⟩ := Finset.mem_product.mp h
  obtain ⟨hi,hd⟩ := Finset.mem_filter.mp hI
  change L * deg I ≤ B / 2 at hd
  refine Finset.mem_biUnion.mpr ⟨I, Finset.mem_filter.mpr ⟨?_,hd.trans (by omega)⟩,
    Finset.mem_image.mpr ⟨u,?_,rfl⟩⟩
  · apply (mem_nats I B).mpr
    intro i
    exact ((mem_nats I _).mp hi i).trans (by omega)
  · apply (mem_ints u _).mpr
    intro j
    have := (mem_ints u _).mp hu j
    omega

theorem half_lower (s l L B : ℕ) :
    B^(s+l) ≤ (2 * (L*l+1))^l * (half s l L B).card := by
  let r := B / 2 / (L*l+1)
  have hsub : nats l r ⊆ degrees l L (B / 2) := by
    intro I hI
    have h : (L*l+1)*r ≤ B/2 := Nat.mul_div_le _ _
    refine Finset.mem_filter.mpr ⟨(mem_nats _ _).mpr fun i =>
      ((mem_nats _ _).mp hI i).trans (by rw [Nat.add_mul,one_mul] at h; omega), ?_⟩
    calc
      L * deg I ≤ L * (l*r) := Nat.mul_le_mul_left _ (deg_le hI)
      _ = L*l*r := by rw [mul_assoc]
      _ ≤ (L*l+1)*r := Nat.mul_le_mul_right _ (Nat.le_succ _)
      _ ≤ B/2 := h
  have ha := Finset.card_le_card hsub
  rw [card_nats] at ha
  have hr : B ≤ (2*(L*l+1))*(r+1) := by
    have : B/2 < (L*l+1)*(r+1) := Nat.lt_mul_div_succ _ (Nat.succ_pos _)
    rw [mul_assoc]
    omega
  rw [card_half, pow_add]
  calc
    _ ≤ (2*(B/2)+1)^s * ((2*(L*l+1))*(r+1))^l :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) s) (Nat.pow_le_pow_left hr l)
    _ = (2*(L*l+1))^l * ((2*(B/2)+1)^s * (r+1)^l) := by rw [mul_pow, mul_left_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ha)

theorem count_lower (s l L B : ℕ) :
    B^(s+l) ≤ (2 * (L*l+1))^l * (region s l L B).card :=
  (half_lower s l L B).trans (Nat.mul_le_mul_left _ (Finset.card_le_card (half_subset s l L B)))

theorem coordinates {x : Exponent s l} (hx : x ∈ region s l L B) :
    tor x ∈ ints s B ∧ aff x ∈ nats l B := by
  obtain ⟨I,hI,h⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp h
  refine ⟨(mem_ints u _).mpr fun j => ?_, (Finset.mem_filter.mp hI).1⟩
  have := (mem_ints u _).mp hu j
  omega

theorem box_upper (s l B : ℕ) : ((ints s B) ×ˢ (nats l B)).card ≤ (2*B+1)^(s+l) := by
  rw [Finset.card_product, card_ints, card_nats, pow_add]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

theorem count_upper (s l L B : ℕ) : (region s l L B).card ≤ (2*B+1)^(s+l) := by
  refine le_trans ?_ (box_upper s l B)
  exact Finset.card_le_card_of_injOn (fun x => (tor x, aff x))
    (fun _ hx => Finset.mem_product.mpr (coordinates hx))
    (fun _ _ _ _ h => Box.ext (congrArg Prod.fst h) (congrArg Prod.snd h))

end RPH.BoxHalf
