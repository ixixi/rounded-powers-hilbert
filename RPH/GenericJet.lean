module

public import RPH.GenericBasis

@[expose] public section


/-! The degree-one part of the translation in the original, finite box.
The remainder can be an arbitrary combination two or more degrees lower. -/
noncomputable section
open Module RPH.GenericBasis
open scoped Classical
namespace RPH.GenericJet
variable {k d l s : ℕ} {A : Type} {E V : Type} [Field E] [AddCommGroup V] [Module E V]

def size (I : Fin l → ℕ) : ℕ := ∑ j, I j

def diff (E : Type) [Field E] (I D : Fin l → ℕ) : (Fin l → E) →ₗ[E] E :=
  ∑ j, (if I = D + Pi.single j 1 then (I j : E) else 0) • LinearMap.proj j

theorem size_add (D : Fin l → ℕ) (j : Fin l) : size (D + Pi.single j 1) = size D + 1 := by
  simp [size,Finset.sum_add_distrib,Finset.sum_pi_single']

theorem diff_entry (I D : Fin l → ℕ) (j : Fin l) :
    diff E I D (Pi.single j 1) = if I = D + Pi.single j 1 then (I j : E) else 0 := by
  rw [diff,LinearMap.sum_apply, Finset.sum_eq_single j]
  · rw [LinearMap.smul_apply]; simp
  · intro i _ h
    rw [LinearMap.smul_apply]; simp [h]
  · simp

theorem diff_zero (E : Type) [Field E] {I D : Fin l → ℕ} (h : size D + 1 ≠ size I) :
    diff E I D = 0 := by
  refine Finset.sum_eq_zero (fun j _ => ?_)
  rw [ite_eq_right (show I ≠ D + Pi.single j 1 from fun e =>
    h ((size_add D j).symm.trans (congrArg size e.symm))),zero_smul]

theorem predecessor {I : Fin l → ℕ} (h : 0 < size I) :
    ∃ (j : Fin l) (D : Fin l → ℕ), 0 < I j ∧ I = D + Pi.single j 1 := by
  obtain ⟨j,hj⟩ : ∃ j, 0 < I j := by
    by_contra! hn
    simp [size,fun j => Nat.eq_zero_of_le_zero (hn j)] at h
  refine ⟨j,I - Pi.single j 1,hj,?_⟩
  funext i
  by_cases hi : i = j
  · subst i; simp [Nat.sub_add_cancel hj]
  · simp [hi]

variable (u : A → Fin s → ℤ) (I : A → Fin l → ℕ) {T : Finset (Fin s → ℤ)}

def first (p : ↥T → Fin l → E) (i j : A) : E :=
  ∑ e : ↥T, if u j = u i + e.val then diff E (I i) (I j) (p e) else 0

theorem first_zero (p : ↥T → Fin l → E) (i j : A) (h : size (I j) + 1 ≠ size (I i)) :
    first u I p i j = 0 := by
  simp [first,diff_zero E h]

theorem first_entry (p : ↥T → Fin l → E) (i j : A) (e : ↥T) (he : u j = u i + e.val) :
    first u I p i j = diff E (I i) (I j) (p e) := by
  rw [first,Finset.sum_eq_single e]
  · exact ite_eq_left he
  · intro b _ hb
    exact ite_eq_right (fun h => hb (Subtype.ext (add_left_cancel (h.symm.trans he))))
  · simp

variable [Fintype A] {x : A → V}

/-- This formula only uses the first two layers of a translated row. -/
def Translation (p : ↥T → Fin l → E) (x y : A → V) : Prop :=
  ∀ i, x i - y i - ∑ j, first u I p i j • x j ∈
    Submodule.span E (x '' {k | size (I k) + 1 < size (I i)})

theorem triangular {p : ↥T → Fin l → E} {y : A → V} (h : Translation u I p x y) :
    Triangular E (size ∘ I) x y := by
  intro i
  let U := Submodule.span E (x '' {k | size (I k) < size (I i)})
  have h₁ : ∑ j, first u I p i j • x j ∈ U := by
    apply Submodule.sum_mem
    intro j _
    by_cases hj : size (I j) < size (I i)
    · exact U.smul_mem _ (Submodule.subset_span ⟨j,hj,rfl⟩)
    · rw [first_zero u I p i j (by omega),zero_smul]
      exact U.zero_mem
  have h₂ : x i - y i - ∑ j, first u I p i j • x j ∈ U :=
    Submodule.span_mono (Set.image_mono (fun j hj => Nat.lt_of_succ_lt hj)) (h i)
  change x i - y i ∈ U
  simpa only [sub_add_cancel] using U.add_mem h₂ h₁

theorem correction_first (P : Selection E (size ∘ I) x d) {p : ↥T → Fin l → E}
    {y : A → V} (h : Translation u I p x y) (i : A) (j : ↥P.kept)
    (hj : size (I j) + 1 = d) : correction P y i j = first u I p i j := by
  have hlow : Submodule.span E (x '' {k | size (I k) + 1 < size (I i)}) ≤
      LinearMap.ker (P.basis.coord j) := by
    rw [Submodule.span_le]
    rintro _ ⟨k,hk,rfl⟩
    change size (I k) + 1 < size (I i) at hk
    have hu : size (I i) ≤ d := P.upper i
    let t : ↥P.kept := ⟨k,P.low k (show size (I k) < d by omega)⟩
    have hne : j ≠ t := by
      intro h
      have e : size (I j) = size (I k) := congrArg (fun b : ↥P.kept => size (I b)) h
      omega
    rw [SetLike.mem_coe,LinearMap.mem_ker,← show P.basis t = x k from P.row t]
    simp [Basis.coord_apply,hne]
  have he := LinearMap.mem_ker.mp (hlow (h i))
  rw [map_sub,sub_eq_zero,map_sum,Finset.sum_eq_single j.val] at he
  · rw [← P.row j,map_smul,Basis.coord_apply,Basis.coord_apply,Basis.repr_self,Finsupp.single_eq_same,smul_eq_mul,
      mul_one] at he
    exact he
  · intro k _ hkj
    by_cases hdeg : size (I k) + 1 = size (I i)
    · have hu : size (I i) ≤ d := P.upper i
      let t : ↥P.kept := ⟨k,P.low k (show size (I k) < d by omega)⟩
      have hne : j ≠ t := fun h => hkj (congrArg Subtype.val h.symm)
      rw [← show P.basis t = x k from P.row t]
      simp [Basis.coord_apply,hne]
    · rw [first_zero u I p i k hdeg,zero_smul,map_zero]
  · simp

variable {u I}

def relationGradient (P : Selection E (size ∘ I) x d) (D : Fin l → ℕ) :
    (Fin l → E) →ₗ[E] E :=
  (∑ j : ↥P.kept, P.basis.repr (x P.missing) j • diff E (I j) D) -
    diff E (I P.missing) D

theorem gradient_nonzero [CharZero E] (P : Selection E (size ∘ I) x d)
    (hi : Function.Injective (fun j => (u j,I j)))
    (hs : ∀ j : ↥P.kept, size (I j) = d → P.basis.repr (x P.missing) j ≠ 0 → u j = u P.missing)
    (hd : 0 < d) :
    ∃ D : Fin l → ℕ, size D + 1 = d ∧ relationGradient P D ≠ 0 := by
  have ht : size (I P.missing) = d := missing_degree P
  obtain ⟨i,D,hpos,he⟩ := predecessor (ht.symm ▸ hd : 0 < size (I P.missing))
  refine ⟨D,(size_add D i).symm.trans ((congrArg size he.symm).trans ht),?_⟩
  intro hz
  have h := congrArg (fun g : (Fin l → E) →ₗ[E] E => g (Pi.single i 1)) hz
  simp only [relationGradient,LinearMap.sub_apply,LinearMap.sum_apply,LinearMap.smul_apply,
    smul_eq_mul,diff_entry,LinearMap.zero_apply,sub_eq_zero,ite_eq_left he] at h
  rw [Finset.sum_eq_zero] at h
  · exact (Nat.cast_ne_zero.mpr hpos.ne' : (I P.missing i:E) ≠ 0) h.symm
  · intro j _
    by_cases hI : I j = D + Pi.single i 1
    · have e := hI.trans he.symm
      have ha : P.basis.repr (x P.missing) j = 0 := by
        by_contra hn
        have hu := hs j ((congrArg size e).trans ht) hn
        exact P.absent (hi (Prod.ext hu e) ▸ j.property)
      rw [ha,zero_mul]
    · rw [ite_eq_right hI,mul_zero]

theorem next_gradient (P : Selection E (size ∘ I) x d)
    (hs : ∀ j : ↥P.kept, size (I j) = d → P.basis.repr (x P.missing) j ≠ 0 → u j = u P.missing)
    {p : ↥T → Fin l → E} {y : A → V} (h : Translation u I p x y)
    {D : Fin l → ℕ} (hd : size D + 1 = d) (e : ↥T)
    (k : ↥P.kept) (hk : I k = D) (he : u k = u P.missing + e.val)
    (hz : P.basis.repr (x P.missing) k - correction P y P.missing k +
      ∑ j : ↥P.kept, P.basis.repr (x P.missing) j * correction P y j k = 0) :
    P.basis.repr (x P.missing) k + relationGradient P D (p e) = 0 := by
  have hk' : size (I k) + 1 = d := hk.symm ▸ hd
  have ht : correction P y P.missing k = diff E (I P.missing) D (p e) := by
    rw [correction_first u I P h _ _ hk',first_entry u I p _ _ e he,hk]
  have heq (j : ↥P.kept) : P.basis.repr (x P.missing) j * correction P y j k =
      P.basis.repr (x P.missing) j * diff E (I j) D (p e) := by
    rw [correction_first u I P h _ _ hk']
    by_cases hj : size (I j) = d
    · by_cases ha : P.basis.repr (x P.missing) j = 0
      · rw [ha,zero_mul,zero_mul]
      · have hu : u k = u j + e.val := by rw [hs j hj ha,he]
        rw [first_entry u I p _ _ e hu,hk]
    · rw [first_zero u I p j k (by omega),diff_zero E (by omega),LinearMap.zero_apply]
  simp only [ht,heq] at hz
  simp only [relationGradient,LinearMap.sub_apply,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
  rw [← add_sub_assoc,add_sub_right_comm]
  exact hz

end RPH.GenericJet
