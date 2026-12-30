module

public import RPH.SparseMixedSystem

@[expose] public section


/-! Top weight components control the Laurent exponents of solutions. -/
noncomputable section
open RPH.Laurent AddMonoidAlgebra Finset
open scoped Classical Pointwise
namespace RPH.Sparse

variable {s d : ℕ} {I : Type}

/-- The entire component of weight n, including all ties. -/
def trunc (w : Exponent s 0 →+ ℤ) (n : ℤ) : R s →+ R s where
  toFun f := ofCoeff (f.coeff.filter (fun u => w u = n))
  map_zero' := by ext u; simp [Finsupp.filter_apply]
  map_add' f g := by ext u; simp [Finsupp.filter_add]

variable {w : Exponent s 0 →+ ℤ} {n m : ℤ} {f g : R s}

theorem trunc_coeff (w : Exponent s 0 →+ ℤ) (n : ℤ) (f : R s) (u : Exponent s 0) :
    (trunc w n f).coeff u = if w u = n then f.coeff u else 0 := rfl

theorem trunc_mem {u : Exponent s 0} :
    u ∈ (trunc w n f).coeff.support ↔ u ∈ f.coeff.support ∧ w u = n := by
  change u ∈ (f.coeff.filter (fun x => w x = n)).support ↔ _
  rw [Finsupp.support_filter,Finset.mem_filter]

theorem trunc_fixed (h : ∀ u ∈ f.coeff.support, w u = n) : trunc w n f = f := by
  ext u
  rw [trunc_coeff]
  exact ite_eq_left_iff.mpr fun he => (Finsupp.notMem_support_iff.mp
    (fun hu => he (h u hu))).symm

theorem trunc_zero_of_lt (h : Bdd w m f) (hlt : m < n) : trunc w n f = 0 := by
  ext u
  rw [trunc_coeff]
  change (if w u = n then f.coeff u else 0) = 0
  exact ite_eq_right_iff.mpr fun he => Finsupp.notMem_support_iff.mp
    (fun hu => (lt_of_le_of_lt (h u hu) hlt).ne he)

theorem trunc_sum (w : Exponent s 0 →+ ℤ) (n : ℤ) (t : Finset I) (F : I → R s) :
    trunc w n (∑ i ∈ t, F i) = ∑ i ∈ t, trunc w n (F i) := map_sum _ _ _

theorem trunc_bdd (w : Exponent s 0 →+ ℤ) (n : ℤ) (f : R s) :
    Bdd w n (trunc w n f) := fun _ hu => (trunc_mem.mp hu).2.le

theorem bdd_sub_trunc (h : Bdd w n f) : Bdd w (n-1) (f - trunc w n f) := by
  intro u hu
  have hh := Finsupp.mem_support_iff.mp hu
  simp only [coeff_sub,Finsupp.sub_apply,trunc_coeff] at hh
  by_cases he : w u = n
  · simp [he] at hh
  rw [ite_eq_right he,sub_zero] at hh
  have := h u (Finsupp.mem_support_iff.mpr hh)
  omega

/-- Projecting a product at the sum of upper bounds preserves the product. -/
theorem trunc_mul (hf : Bdd w n f) (hg : Bdd w m g) :
    trunc w (n+m) (f*g) = trunc w n f * trunc w m g := by
  have ht : trunc w (n+m) (trunc w n f * trunc w m g) =
      trunc w n f * trunc w m g := by
    apply trunc_fixed
    intro u hu
    obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_add.mp (support_coeff_mul_subset _ _ hu)
    rw [map_add,(trunc_mem.mp hx).2,(trunc_mem.mp hy).2]
  have he : f*g - trunc w n f * trunc w m g =
      (f - trunc w n f)*g + trunc w n f*(g - trunc w m g) := by ring
  have hb : Bdd w (n+m-1) (f*g - trunc w n f * trunc w m g) := by
    rw [he]
    exact (((bdd_sub_trunc hf).mul hg).mono_bound (by omega)).add
      (((trunc_bdd w n f).mul (bdd_sub_trunc hg)).mono_bound (by omega))
  have hz := trunc_zero_of_lt hb (show n+m-1 < n+m by omega)
  rwa [map_sub,ht,sub_eq_zero] at hz

/-- Projection to a maximal weight reduces the equations to the
unperturbed columns. The correction columns are strictly lower. -/
theorem bdd_columns (w : Exponent s 0 →+ ℤ) (n : ℤ) (M E : I → Fin d → R s)
    (hm : ∀ i j, ∀ x ∈ (M i j).coeff.support, w x = 0)
    (he : ∀ i j, Bdd w (-1) (E i j))
    (hr : ∀ L : Fin d → Fr s, (∀ i, (∑ j, L j * algebraMap (R s) (Fr s) (M i j)) = 0) →
      ∀ j, L j = 0)
    (q : Fin d → R s) (hh : ∀ i, Bdd w n (∑ j, q j * (M i j - E i j))) :
    ∀ j, Bdd w n (q j) := by
  intro a u hu
  by_contra! h
  let T := univ.biUnion (fun j => (q j).coeff.support)
  have ht (j : Fin d) (x : Exponent s 0) (hx : x ∈ (q j).coeff.support) : x ∈ T :=
    mem_biUnion.mpr ⟨j,mem_univ _,hx⟩
  obtain ⟨v,hv,hmax⟩ := exists_max_image T w ⟨u,ht a u hu⟩
  let b := w v
  have hb : n < b := h.trans_le (hmax u (ht a u hu))
  have hq (j : Fin d) : Bdd w b (q j) := fun x hx => hmax x (ht j x hx)
  have htop (i : I) (j : Fin d) :
      trunc w b (q j * (M i j - E i j)) = trunc w b (q j) * M i j := by
    have hm' : Bdd w 0 (M i j) := fun x hx => (hm i j x hx).le
    have hm0 := trunc_mul (hq j) hm'
    rw [add_zero,trunc_fixed (hm i j)] at hm0
    have he0 := trunc_zero_of_lt ((hq j).mul (he i j)) (show b + -1 < b by omega)
    rw [mul_sub,map_sub,hm0,he0,sub_zero]
  have hsum (i : I) : (∑ j, trunc w b (q j) * M i j) = 0 := by
    have hz := trunc_zero_of_lt (hh i) hb
    rw [trunc_sum] at hz
    simpa only [htop] using hz
  let φ := algebraMap (R s) (Fr s)
  have hzero : ∀ j, φ (trunc w b (q j)) = 0 := by
    apply hr (fun j => φ (trunc w b (q j)))
    intro i
    simpa only [map_sum,map_mul,map_zero,φ] using congrArg φ (hsum i)
  obtain ⟨j,_,hj⟩ := mem_biUnion.mp hv
  have hzero' : trunc w b (q j) = 0 :=
    IsFractionRing.injective (R s) (Fr s) ((hzero j).trans (map_zero φ).symm)
  have hv' : v ∈ (trunc w b (q j)).coeff.support := trunc_mem.mpr ⟨hj,rfl⟩
  simp [hzero'] at hv'

end RPH.Sparse
