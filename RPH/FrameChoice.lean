module

public import RPH.RankLink
public import RPH.Descent
public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.FieldTheory.Normal.Closure

@[expose] public section


/-! Construct a frame over a common normal field. Its power can be
required to be divisible by any prescribed positive integer. -/
noncomputable section
open scoped Classical
open Multiplicative IntermediateField
namespace RPH.Frame
variable {K : Type} [Field K] [NumberField K] {k : ℕ}

theorem powered_basis {G : Type} [CommGroup G] (H : Subgroup G) (h : H.FG)
    {m : ℕ} (hm : 0 < m) :
    ∃ (M : ℕ), 0 < M ∧ m ∣ M ∧
    ∃ (s : ℕ) (g : Multiplicative (Fin s → ℤ) →* G),
      Function.Injective g ∧ g.range = H.map (powMonoidHom M) := by
  have : Group.FG H := (Group.fg_iff_subgroup_fg _).mpr h
  obtain ⟨I,J,fI,fJ,p,hp,e,⟨E⟩⟩ := CommGroup.equiv_free_prod_prod_multiplicative_zmod H
  let T := (i : I) → Multiplicative (ZMod (p i ^ e i))
  have hp' (i) : NeZero (p i ^ e i) := ⟨pow_ne_zero _ (hp i).ne_zero⟩
  have hT : Finite T := by unfold T; infer_instance
  let M := Nat.card T * m
  have hM : 0 < M := Nat.mul_pos Nat.card_pos hm
  let F : Multiplicative (Fin (Fintype.card J) → ℤ) ≃* (J → Multiplicative ℤ) :=
    (MulEquiv.piMultiplicative _).trans
      (MulEquiv.arrowCongr (Fintype.equivFin J).symm (MulEquiv.refl _))
  let g := H.subtype.comp (E.symm.toMonoidHom.comp
    ((MonoidHom.inl _ T).comp ((powMonoidHom M).comp F.toMonoidHom)))
  have hg (x) : g x = (E.symm ((F x)^M,1) : H) := rfl
  refine ⟨M,hM,dvd_mul_left _ _,_,g,?_,?_⟩
  · intro x y he
    rw [hg,hg] at he
    exact F.injective (pow_left_injective hM.ne'
      (congrArg Prod.fst (E.symm.injective (Subtype.val_injective he))))
  ext z
  constructor
  · rintro ⟨x,rfl⟩
    refine ⟨E.symm (F x,1),(E.symm (F x,1)).property,?_⟩
    change ((E.symm (F x,1)) ^ M : H).val = _
    rw [← map_pow,Prod.pow_mk,one_pow,hg]
  · rintro ⟨y,hy,rfl⟩
    let z : H := ⟨y,hy⟩
    refine ⟨F.symm (E z).1,?_⟩
    rw [hg,F.apply_symm_apply]
    change (E.symm ((E z).1 ^ M,1)).val = (z ^ M).val
    apply congrArg Subtype.val
    apply E.injective
    rw [E.apply_symm_apply,map_pow]
    apply Prod.ext
    · rfl
    change (1 : T) = (E z).2 ^ (Nat.card T * m)
    rw [pow_mul,pow_card_eq_one',one_pow]

theorem exists_with_lift [IsGalois ℚ K] (s : K →ₐ[ℚ] ℂ) (a : Fin k → ℝ)
    (b : Fin k → K) (h : ∀ i, s (b i) = a i) (hn : ∀ i, b i ≠ 0)
    {m : ℕ} (hm : 0 < m) :
    ∃ f : Frame a K, f.incl = s ∧ f.b = b ∧ m ∣ f.M := by
  let A := fun t : (K ≃ₐ[ℚ] K) × Fin k =>
    Units.mk0 (t.1 (b t.2)) ((map_ne_zero_iff t.1 t.1.injective).mpr (hn _))
  let H := Subgroup.closure (Set.range A)
  have hH : H.FG := (Subgroup.fg_iff _).mpr ⟨_,rfl, Set.finite_range _⟩
  obtain ⟨M,hM,hd,r,g,hi,hg⟩ := powered_basis H hH hm
  unfold H at hg
  rw [MonoidHom.map_closure, ← Set.range_comp] at hg
  have hr : g.range = Subgroup.closure
      {x : Kˣ | ∃ (σ : K ≃ₐ[ℚ] K) (i : Fin k), (x : K) = σ (b i ^ M)} := by
    rw [hg]
    congr 1
    ext z
    constructor
    · rintro ⟨⟨σ,i⟩,rfl⟩
      exact ⟨σ,i,by simp [A]⟩
    · rintro ⟨σ,i,hz⟩
      exact ⟨(σ,i),Units.ext (by simp [A,hz])⟩
  have hc (t : (K ≃ₐ[ℚ] K) × Fin k) : ∃ u, (g (ofAdd u) : K) = t.1 (b t.2 ^ M) := by
    have ha : A t ^ M ∈ g.range := by
      rw [hg]; exact Subgroup.subset_closure ⟨t,rfl⟩
    obtain ⟨u,hu⟩ := ha
    exact ⟨u.toAdd,by simp [hu,A]⟩
  choose w hw using hc
  let f : Frame a K := {
    incl := s, b := b, lift := h, M := M, pos := hM, s := r, g := g, free := hi,
    generated := hr, support := Finset.univ.image w
    covers := fun σ i => ⟨w (σ,i), Finset.mem_image_of_mem _ (Finset.mem_univ _),hw (σ,i)⟩ }
  exact ⟨f,rfl,rfl,hd⟩


theorem field_of_algebraic (a : Fin k → ℝ) (ha : ∀ i, IsAlgebraic ℚ (a i)) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsGalois ℚ L)
      (s : L →ₐ[ℚ] ℂ) (b : Fin k → L), ∀ i, s (b i) = a i := by
  let A := fun i => (a i : ℂ)
  let E := IntermediateField.adjoin ℚ (Set.range A)
  have : FiniteDimensional ℚ E := by
    refine IntermediateField.finiteDimensional_adjoin ?_
    rintro _ ⟨i,rfl⟩
    exact (isIntegral_algebraMap_iff (A := ℝ)).mpr (isAlgebraic_iff_isIntegral.mp (ha i))
  let L := IntermediateField.normalClosure ℚ E ℂ
  have : IsNormalClosure ℚ E L :=
    Algebra.IsAlgebraic.isNormalClosure_normalClosure fun _ => IsAlgClosed.splits _
  have : Normal ℚ L := IsNormalClosure.normal (K := E)
  have : NumberField L := NumberField.of_module_finite ℚ L
  have : IsGalois ℚ L := ⟨⟩
  have hb (i) : A i ∈ L := E.le_normalClosure (IntermediateField.subset_adjoin ℚ _ ⟨i,rfl⟩)
  exact ⟨L,inferInstance,inferInstance,inferInstance,L.val,fun i => ⟨A i,hb i⟩,fun _ => rfl⟩

theorem exists_tuple (a : Fin k → ℝ) (ha : ∀ i, IsAlgebraic ℚ (a i)) (h : ∀ i, 1 < a i)
    {m : ℕ} (hm : 0 < m) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (f : Frame a L), m ∣ f.M := by
  obtain ⟨L,_,_,_,s,b,hb⟩ := field_of_algebraic a ha
  have hn (i) : b i ≠ 0 := by
    intro he
    have he' : (0 : ℝ) = a i := by
      have ht := hb i
      rw [he,map_zero] at ht
      exact_mod_cast ht
    exact (zero_lt_one.trans (h i)).ne he'
  obtain ⟨f,_,_,hd⟩ := exists_with_lift s a b hb hn hm
  exact ⟨L,inferInstance,inferInstance,f,hd⟩

theorem exists_consecutive {X : ℝ} (hX : 1 < X) (ha : IsAlgebraic ℚ X) (k : ℕ) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (f : Frame (consecutive X k) L)
       (x : L), f.incl x = X ∧
      (0 < Rank.collapse f.incl x → 2 * Rank.collapse f.incl x ∣ f.M) := by
  obtain ⟨L,_,_,_,s,b,hb⟩ := field_of_algebraic (fun _ : Fin 1 => X) (fun _ => ha)
  let x := b 0
  have he : s x = X := hb 0
  have hn : x ≠ 0 := by
    intro h
    rw [h,map_zero] at he
    have hh : (0 : ℝ) = X := by exact_mod_cast he
    exact (zero_lt_one.trans hX).ne hh
  let m := 2 * max 1 (Rank.collapse s x)
  have hm : 0 < m := Nat.mul_pos (by decide) (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
  obtain ⟨f,hf,_,hd⟩ := exists_with_lift s (consecutive X k) (fun i => x ^ (i.val+1))
    (by intro i; simp [he,consecutive]) (fun _ => pow_ne_zero _ hn) hm
  refine ⟨L,inferInstance,inferInstance,f,x,hf.symm ▸ he,?_⟩
  rw [hf]
  intro hp
  exact (show 2 * Rank.collapse s x = m from by unfold m; rw [max_eq_right hp]) ▸ hd

/-- Choose the Galois field, the frame and a multiple of twice the
collapse exponent. The remaining finite-threshold input concerns
only small fibres after power substitution. -/
theorem threshold_choice {X : ℝ} (hX : 1 < X) (ha : IsAlgebraic ℚ X) (hk : 0 < k) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (f : Frame (consecutive X k) L)
      (x : L), f.incl x = X ∧
      (0 < Rank.collapse f.incl x → 2 * Rank.collapse f.incl x ∣ f.M) ∧
      ((IsIntegral ℤ x → 0 < Rank.collapse f.incl x →
        f.SmallFibres (Rank.collapse f.incl x) f.s) →
        (BelowThreshold f.incl x k ↔ f.Good)) := by
  obtain ⟨L,_,_,f,x,he,hd⟩ := exists_consecutive hX ha k
  refine ⟨L,inferInstance,inferInstance,f,x,he,hd,?_⟩
  intro hsmall
  exact f.threshold_rank hX hk he fun hi hp =>
    ⟨dvd_trans (dvd_mul_left _ _) (hd hp), hsmall hi hp⟩


theorem threshold_consequences {X : ℝ} (hX : 1 < X) (ha : IsAlgebraic ℚ X) (hk : 0 < k) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (f : Frame (consecutive X k) L)
      (x : L), f.incl x = X ∧
      (0 < Rank.collapse f.incl x → 2 * Rank.collapse f.incl x ∣ f.M) ∧
      ((IsIntegral ℤ x → 0 < Rank.collapse f.incl x →
        f.SmallFibres (Rank.collapse f.incl x) f.s) →
        f.ImageThin →
        (f.Good → RegularSpecializations (consecutive X k)) →
        (f.Good → RootExclusion (consecutive X k)) →
        (∀ B D, 1 ≤ B → 1 ≤ D → ResolventConstruction k B D) →
        ∀ z, BoundedRounding (consecutive X k) z →
          (BelowThreshold f.incl x k ↔ PolyUH ℚ z) ∧
          (PolyUH ℚ z ↔ Uniform (consecutive X k)) ∧
          (Uniform (consecutive X k) → AllPolyUH z)) := by
  obtain ⟨L,_,_,f,x,he,hd,hcrit⟩ := threshold_choice hX ha hk
  refine ⟨L,inferInstance,inferInstance,f,x,he,hd,?_⟩
  intro hf him hreg hroot hr z hz
  obtain ⟨h₁,h₂⟩ := f.tuple_reduction him (Descent.thin_descent k) hreg hroot hr hz
  exact ⟨(hcrit hf).trans h₁,h₂⟩


theorem tuple_consequences {a : Fin k → ℝ} (f : Frame a K)
    (him : f.ImageThin)
    (hreg : f.Good → RegularSpecializations a)
    (hroot : f.Good → RootExclusion a)
    (hr : ∀ B D, 1 ≤ B → 1 ≤ D → ResolventConstruction k B D)
    {z : ℕ → Fin k → ℤ} (hz : BoundedRounding a z) :
    (f.Good ↔ PolyUH ℚ z) ∧ (PolyUH ℚ z ↔ Uniform a) ∧ (Uniform a → AllPolyUH z) :=
  f.tuple_reduction him (Descent.thin_descent k) hreg hroot hr hz

theorem necessary_from_image {a : Fin k → ℝ} (f : Frame a K) (him : f.ImageThin)
    {z : ℕ → Fin k → ℤ} (hz : BoundedRounding a z) (hu : PolyUH ℚ z) : f.Good :=
  f.necessary him (Descent.thin_descent k) hz hu

end RPH.Frame
