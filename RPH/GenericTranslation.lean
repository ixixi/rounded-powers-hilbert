module

public import RPH.GenericBox

@[expose] public section


/-! Translation in the finite box, proved by converting one affine factor
at a time. Two or more converted factors contribute only to lower degrees. -/
noncomputable section
open Module RPH.GenericBasis RPH.GenericJet RPH.GenericBox
open scoped Classical
namespace RPH.GenericTranslation
variable {s l d : ℕ} {L B : ℤ} {E F : Type} [Field E] [CommRing F] [Algebra E F]
    {T : Finset (Fin s → ℤ)} (p : ↥T → Fin l → E)

abbrev Cell (s l d : ℕ) (L B : ℤ) := ↥(box s l d L B)
variable [Fintype (Cell s l d L B)]

def powProduct (z : Fin l → F) (I : Fin l → ℕ) : F := ∏ j, z j ^ I j

theorem powProduct_step (z : Fin l → F) (I : Fin l → ℕ) (j : Fin l) :
    powProduct z (I + Pi.single j 1) = powProduct z I * z j := by
  simp only [powProduct,Pi.add_apply,pow_add,Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_eq_single j]
  · simp
  · intro i _ hi; simp [hi]
  · simp

def mon (t : (Fin s → ℤ) → F) (z : Fin l → F) (i : Index s l) : F :=
  t i.1 * powProduct z i.2

def shift (t : (Fin s → ℤ) → F) (z : Fin l → F) (j : Fin l) : F :=
  z j - ∑ e : ↥T, p e j • t e

def mix (t : (Fin s → ℤ) → F) (z : Fin l → F) (u : Fin s → ℤ)
    (I J : Fin l → ℕ) : F := t u * powProduct z I * powProduct (shift p t z) J

theorem mix_step (t : (Fin s → ℤ) → F) (ht : ∀ a b, t (a+b) = t a * t b)
    (z : Fin l → F) (u : Fin s → ℤ) (I J : Fin l → ℕ) (j : Fin l) :
    mix p t z u I (J + Pi.single j 1) = mix p t z u (I + Pi.single j 1) J -
      ∑ e : ↥T, p e j • mix p t z (u+e.val) I J := by
  simp only [mix,powProduct_step,shift,mul_sub,Finset.mul_sum,ht]
  congr 1
  · ring
  · apply Finset.sum_congr rfl
    intro e _
    simp only [Algebra.smul_def]
    ring

/-- J counts the affine factors already converted, and H is the total exponent. -/
def part (u : Fin s → ℤ) (H J : Fin l → ℕ) (b : Index s l) : E :=
  ∑ e : ↥T, if b.1 = u + e.val then
    ∑ j, (if H = b.2 + Pi.single j 1 then (J j:E) else 0) * p e j else 0

omit [Fintype (Cell s l d L B)] in
theorem part_first (a : Cell s l d L B) (b : Cell s l d L B) :
    part p a.val.1 a.val.2 a.val.2 b.val =
      first (fun i : Cell s l d L B => i.val.1) (fun i => i.val.2) p a b := by
  simp only [part,first,diff,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,LinearMap.proj_apply]

theorem part_zero (u : Fin s → ℤ) (H J : Fin l → ℕ) (b : Index s l)
    (h : size b.2 + 1 ≠ size H) : part p u H J b = 0 := by
  have hne (j) : H ≠ b.2 + Pi.single j 1 :=
    fun he => h ((size_add b.2 j).symm.trans (congrArg size he.symm))
  simp [part,hne]

theorem part_step (u : Fin s → ℤ) (D J : Fin l → ℕ) (j : Fin l) (b : Index s l) :
    part p u (D + Pi.single j 1) (J + Pi.single j 1) b =
      part p u (D + Pi.single j 1) J b +
        ∑ e : ↥T, if b = (u+e.val,D) then p e j else 0 := by
  rw [part,part,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : b.1 = u + e.val
  · rw [ite_eq_left h,ite_eq_left h]
    have hc (i : Fin l) :
        (if D + Pi.single j 1 = b.2 + Pi.single i 1 then (((J + Pi.single j 1 : Fin l → ℕ) i : ℕ) : E) else 0) * p e i =
        (if D + Pi.single j 1 = b.2 + Pi.single i 1 then (J i:E) else 0) * p e i +
          if j = i then (if b.2 = D then p e j else 0) else 0 := by
      by_cases hi : j = i
      · subst i
        by_cases hd : b.2 = D
        · simp [hd,add_mul]
        · simp [hd,Ne.symm hd]
      · simp [hi,Ne.symm hi]
    simp only [hc,Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    simp [Prod.ext_iff,h]
  · have he : b ≠ (u+e.val,D) := fun he => h (congrArg Prod.fst he)
    simp [h,he]

variable (x : Cell s l d L B → F)

def jet (u : Fin s → ℤ) (H J : Fin l → ℕ) : F :=
  ∑ b : Cell s l d L B, part p u H J b.val • x b

theorem jet_step (u : Fin s → ℤ) (D J : Fin l → ℕ) (j : Fin l)
    (h : ∀ e : ↥T, (u+e.val,D) ∈ box s l d L B) :
    jet p x u (D + Pi.single j 1) (J + Pi.single j 1) =
      jet p x u (D + Pi.single j 1) J +
        ∑ e : ↥T, p e j • x ⟨(u+e.val,D),h e⟩ := by
  simp only [jet,part_step,add_smul,Finset.sum_smul,Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  rw [Finset.sum_eq_single (⟨(u+e.val,D),h e⟩ : Cell s l d L B)]
  · simp
  · intro b _ hb
    rw [ite_eq_right (fun h => hb (Subtype.ext h)),zero_smul]
  · simp

def low (E : Type) [Field E] [Algebra E F] (n : ℕ) : Submodule E F :=
  Submodule.span E (x '' {b | size b.val.2 < n})

theorem jet_low (u : Fin s → ℤ) (H J : Fin l → ℕ) :
    jet p x u H J ∈ low x E (size H) := by
  apply Submodule.sum_mem
  intro b _
  by_cases hb : size b.val.2 < size H
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨b,hb,rfl⟩)
  · rw [part_zero p _ _ _ _ (by omega),zero_smul]
    exact Submodule.zero_mem _


variable (t : (Fin s → ℤ) → F) (z : Fin l → F)

def original (i : Cell s l d L B) := mon t z i.val

theorem mix_error (ht : ∀ a b, t (a+b) = t a * t b)
    (hT : ∀ e ∈ T, ∀ i, |e i| ≤ L)
    (u : Fin s → ℤ) (I J : Fin l → ℕ) (hbox : (u,I+J) ∈ box s l d L B) :
    let x : Cell s l d L B → F := original t z
    mon t z (u,I+J) - mix p t z u I J - jet p x u (I+J) J ∈ low x E (size (I+J) - 1) := by
  induction J using WellFounded.induction (measure size).wf generalizing I u with
  | h J ih =>
    by_cases hJ : 0 < size J
    case neg =>
      have hz : J = 0 := by
        funext i
        exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (f := J) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i)).trans (Nat.le_of_not_gt hJ))
      subst J
      simp [mon,mix,powProduct,jet,part]
    obtain ⟨j,J',hj,rfl⟩ := predecessor hJ
    let X : Cell s l d L B → F := original t z
    let D := I + J'
    have hD : I + (J' + Pi.single j 1) = D + Pi.single j 1 := (add_assoc _ _ _).symm
    have hD' : I + Pi.single j 1 + J' = D + Pi.single j 1 := add_right_comm _ _ _
    rw [hD] at hbox
    have hs (e : ↥T) : (u+e.val,D) ∈ box s l d L B :=
      step hbox (size_add D j).symm (hT e e.property)
    have hlt : size J' < size (J' + Pi.single j 1) := by rw [size_add]; omega
    have h₁ := ih J' hlt u (I + Pi.single j 1) (by rw [hD'];exact hbox)
    dsimp only at h₁ ⊢
    rw [hD',size_add,Nat.add_sub_cancel] at h₁
    have h₂ (e : ↥T) :
        X ⟨(u+e.val,D),hs e⟩ - mix p t z (u+e.val) I J' ∈ low X E (size D) := by
      have h₂ := ih J' hlt (u+e.val) I (hs e)
      have hm : low X E (size D - 1) ≤ low X E (size D) :=
        Submodule.span_mono (Set.image_mono (fun _ hb => lt_of_lt_of_le hb (Nat.sub_le _ _)))
      have h : mon t z (u+e.val,D) - mix p t z (u+e.val) I J' - jet p X (u+e.val) D J' ∈
          low X E (size D) := hm h₂
      change mon t z (u+e.val,D) - mix p t z (u+e.val) I J' ∈ low X E (size D)
      simpa only [sub_add_cancel] using
        (low X E (size D)).add_mem h (jet_low p X (u+e.val) D J')
    have hc : ∑ e : ↥T, p e j • (X ⟨(u+e.val,D),hs e⟩ - mix p t z (u+e.val) I J') ∈
        low X E (size D) := Submodule.sum_mem _ fun e _ => Submodule.smul_mem _ _ (h₂ e)
    simp only [smul_sub,Finset.sum_sub_distrib] at hc
    rw [hD,size_add,Nat.add_sub_cancel,mix_step p t ht,jet_step p _ _ _ _ _ hs]
    convert (low X E (size D)).sub_mem h₁ hc using 1
    abel

theorem translated (ht : ∀ a b, t (a+b) = t a * t b)
    (hT : ∀ e ∈ T, ∀ i, |e i| ≤ L) :
    Translation (fun i : Cell s l d L B => i.val.1) (fun i => i.val.2)
      p (original t z) (original t (shift p t z)) := by
  intro i
  have h := mix_error p t z ht hT i.val.1 0 i.val.2 (show (i.val.1,0+i.val.2) ∈ box s l d L B by
    rw [zero_add]; exact i.property)
  have hset : {j : Cell s l d L B | size j.val.2 < size i.val.2 - 1} =
      {j : Cell s l d L B | size j.val.2 + 1 < size i.val.2} := by
    ext j; simp only [Set.mem_ofPred_eq];omega
  have hj : jet p (original t z : Cell s l d L B → F) i.val.1 i.val.2 i.val.2 =
      ∑ b : Cell s l d L B, first (fun i : Cell s l d L B => i.val.1)
        (fun i => i.val.2) p i b • original t z b :=
    Finset.sum_congr rfl (fun b _ => congrArg (· • original t z b) (part_first p i b))
  dsimp only at h
  rw [zero_add,hj,low,hset] at h
  simpa only [original,mix,mon,powProduct,Pi.zero_apply,pow_zero,Finset.prod_const_one,mul_one] using h

end RPH.GenericTranslation
