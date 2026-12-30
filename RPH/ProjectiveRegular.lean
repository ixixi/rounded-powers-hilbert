module

public import RPH.ProjectiveBoundary
public import RPH.WeightedTranslation

@[expose] public section


/-! Membership of an affine coordinate in the ring of regular functions
on an open chart. The two signed directions generate all characters. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
open RPH.ModelHeight RPH.Laurent RPH.GenericLaurent RPH.WeightedTranslation
namespace RPH.ProjectiveLine
attribute [local instance] chart_open
variable {R : Type} [CommRing R] {Y : Scheme.{0}} (i : affine R ⟶ Y)

def restrict : Γ(Y, ⊤) →+* R := (i.appTop ≫ (Scheme.ΓSpecIso (.of R)).hom).hom

theorem in_range {A : Type} [CommRing A] (f : Y ⟶ affine A)
    (g : A →+* R) (he : i ≫ f = pull g) (r : A) : g r ∈ (restrict i).range := by
  refine ⟨f.appTop ((Scheme.ΓSpecIso (.of A)).inv r),?_⟩
  have h : (Scheme.ΓSpecIso (.of A)).inv ≫ f.appTop ≫ i.appTop ≫
      (Scheme.ΓSpecIso (.of R)).hom = CommRingCat.ofHom g := by
    rw [← Category.assoc f.appTop,← Scheme.Hom.comp_appTop,he,pull,
      Scheme.ΓSpecIso_naturality,Iso.inv_hom_id_assoc]
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h) r

theorem pull_value (t : Γ(Y, ⊤)) :
    i ≫ Y.toSpecΓ ≫ atValue t = atValue (restrict i t) := by
  rw [← Category.assoc,Scheme.toSpecΓ_naturality,← SpecMap_ΓSpecIso_hom,
    ← Spec.map_comp]
  exact atValue_map (restrict i) _

theorem regular [IsReduced Y] [IsDominant i] (q : Y ⟶ line) (r : R)
    (he : i ≫ q = atValue r ≫ chart) :
    (∀ y, q y ∈ Set.range chart) ↔ r ∈ (restrict i).range := by
  constructor
  · intro h
    have hq : Set.range q ⊆ Set.range chart := by rintro _ ⟨y,rfl⟩; exact h y
    let f := IsOpenImmersion.lift chart q hq
    have hf : f ≫ chart = q := IsOpenImmersion.lift_fac _ _ _
    have e : i ≫ f = atValue r := by rw [← cancel_mono chart,Category.assoc,hf,he]
    have H := in_range i f (substitute r) e Polynomial.X
    simpa [substitute] using H
  · rintro ⟨t,rfl⟩
    have h : q = Y.toSpecΓ ≫ atValue t ≫ chart := by
      apply ext_of_isDominant i
      rw [he,← pull_value,Category.assoc,Category.assoc]
    rw [h]
    exact fun y => ⟨(Y.toSpecΓ ≫ atValue t) y,rfl⟩

theorem character_mem {s : ℕ} {L : Type} [Field L] (A : Subring L)
    (χ : (Fin s → ℤ) → L) (h₀ : χ 0 = 1) (ha : ∀ a b, χ (a + b) = χ a * χ b)
    (h : ∀ j, χ (direction j) ∈ A) (b : Fin s → ℤ) : χ b ∈ A := by
  have step (j : Fin s × Bool) (n : ℕ) : χ (n • direction j) ∈ A := by
    induction n with
    | zero => rw [zero_smul,h₀]; exact A.one_mem
    | succ n ih =>
      rw [succ_nsmul,ha]
      exact A.mul_mem ih (h j)
  have one (j : Fin s) (z : ℤ) : χ (Pi.single j z) ∈ A := by
    cases z with
    | ofNat n => simpa [direction,← Pi.single_smul'] using step (j,true) n
    | negSucc n => simpa [direction,← Pi.single_smul',Int.negSucc_eq] using step (j,false) (n+1)
  have hb : b = ∑ j, Pi.single j (b j) := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply]
  have hm (t : Finset (Fin s)) : χ (∑ j ∈ t, Pi.single j (b j)) ∈ A := by
    induction t using Finset.induction_on with
    | empty => rw [Finset.sum_empty,h₀]; exact A.one_mem
    | @insert a t ha' ih =>
      rw [Finset.sum_insert ha',ha]
      exact A.mul_mem (one _ _) ih
  exact hb.symm ▸ hm _

theorem laurent_mem {E Ω : Type} [Field E] [Field Ω] {s l : ℕ}
    [Algebra (RingOf E s l) Ω] (ι : R →+* Ω) (hι : Function.Injective ι)
    (u : Index s l → R) (hu : ∀ j, ι (u j) = algebraMap (RingOf E s l) Ω (monomial E s l j))
    (A : Subring R) (h : ∀ j, u (.inl j) ∈ A)
    (x : R) (b : Fin s → ℤ) (hb : ι x = algebraMap (RingOf E s l) Ω (torusMon E l b)) :
    x ∈ A := by
  let χ (a : Fin s → ℤ) := algebraMap (RingOf E s l) Ω (torusMon E l a)
  have hm : ι x ∈ A.map ι := by
    rw [hb]
    exact character_mem (A.map ι) χ (by simp [χ,torus_zero])
      (by intros; simp [χ,torus_mul]) (fun j => ⟨_,h j,hu _⟩) b
  obtain ⟨w,hw,e⟩ := hm
  exact hι e ▸ hw

end RPH.ProjectiveLine
