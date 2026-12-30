module

public import RPH.BoxKernel

@[expose] public section


/-! At each place translate back the retained monomials. They give a basis of
the same image in the extension field. -/
noncomputable section
open RPH.Laurent Module AddMonoidAlgebra
open scoped Classical
namespace RPH.Box.Data
variable {s l L B : ℕ} {E J Ω : Type} [Field E] [Fintype J] [Field Ω]
  [Algebra (FractionRing (RingOf E s l)) Ω]
  {D : Data s l E J Ω}
local notation "R₀" => RingOf E s l
local notation "T₀" => FractionRing (RingOf E s l)

structure Chart (D : Data s l E J Ω) (L : ℕ) where
  hs : 0 < s
  hL : 0 < L
  τ : R₀ ≃ₐ[E] R₀
  preserved : ∀ (i : Face s) (F : R₀) (B : ℤ),
    (∀ x ∈ (τ F).coeff.support, forms L i x ≤ B) ↔
    ∀ x ∈ F.coeff.support, forms L i x ≤ B
  w : Exponent s l →+ ℝ
  μ : Exponent s l
  lead : Leads w (τ (D.F^D.a)) μ

namespace Chart
variable (C : D.Chart L)

theorem within (c : Face s → ℤ) (u : R₀) (B : ℕ) :
    (C.τ u).coeff.support ⊆ corrected l L B c ↔ u.coeff.support ⊆ corrected l L B c := by
  have eq (p : R₀) : p.coeff.support ⊆ corrected l L B c ↔
      ∀ i, ∀ x ∈ p.coeff.support, forms L i x ≤ (B : ℤ) - c i :=
    ⟨fun h i x hx => (mem_corrected c C.hs C.hL _).mp (h hx) i,
      fun h x hx => (mem_corrected c C.hs C.hL _).mpr fun i => h i x hx⟩
  rw [eq,eq]
  exact forall_congr' fun i => C.preserved i u _

theorem back (u : R₀) (B : ℕ) (hu : u.coeff.support ⊆ region s l L B) :
    (C.τ.symm u).coeff.support ⊆ region s l L B := by
  intro y hy
  apply (region_eq C.hL C.hs _).mpr
  intro i
  refine (C.preserved i _ _).mp ?_ y hy
  rw [AlgEquiv.apply_symm_apply]
  exact fun x hx => (region_eq C.hL C.hs _).mp (hu hx) i

theorem leading_bound (i : Face s) : forms L i C.μ ≤ D.c L i :=
  (C.preserved i (D.F^D.a) (D.c L i)).mpr
    ((D.max_support L).1 i none) _ C.lead.1

def omitted (B : ℕ) := (D.middle L B).image (· + C.μ)

theorem omitted_subset (B : ℕ) : C.omitted B ⊆ region s l L B :=
  fits _ C.hs C.hL C.leading_bound B

theorem omitted_card (B : ℕ) : (C.omitted B).card = (D.middle L B).card :=
  Finset.card_image_of_injective _ (add_left_injective C.μ)

def retained (B : ℕ) : Option J → Finset (Exponent s l)
  | some _ => region s l L B
  | none => region s l L B \ C.omitted B

theorem retained_subset (B : ℕ) (i : Option J) : C.retained B i ⊆ region s l L B := by
  cases i
  · exact Finset.sdiff_subset
  · exact Finset.Subset.refl _

theorem retained_card (B : ℕ) :
    (C.retained B none).card = (region s l L B).card - (D.middle L B).card := by
  rw [retained,Finset.card_sdiff_of_subset (C.omitted_subset B), C.omitted_card]

def includeRows (B : ℕ) : Rows E (C.retained B) →ₗ[E] domain E J (region s l L B) where
  toFun x i := ⟨C.τ.symm (x i).val, C.back _ _ (Finset.Subset.trans
    (show (x i).val.coeff.support ⊆ C.retained B i from (x i).property) (C.retained_subset B i))⟩
  map_add' x y := funext fun i => Subtype.ext (map_add C.τ.symm (x i).val (y i).val)
  map_smul' c x := funext fun i => Subtype.ext (map_smul C.τ.symm.toLinearEquiv c (x i).val)

variable [Algebra E Ω] [IsScalarTower E (FractionRing (RingOf E s l)) Ω]

def retainedMap (B : ℕ) :
    Rows E (C.retained B) →ₗ[E] LinearMap.range (D.projection L B) :=
  (D.projection L B).rangeRestrict.comp (C.includeRows B)

theorem independent (B : ℕ) : Function.Injective (C.retainedMap B) := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro x hx
  have hx' : boxMap D.b D.ζ (region s l L B) (C.includeRows B x) = 0 :=
    congrArg Subtype.val hx
  obtain ⟨u,hu⟩ := (kernel_box D.b D.ζ D.prime D.a D.A D.indiv D.clear _ _).mp hx'
  have hs : u.coeff.support ⊆ D.middle L B := by
    refine (D.restriction C.hs C.hL B _).mp fun i => ?_
    rw [P,← hu i]
    exact (C.includeRows B x i).property
  have hz (i) : (x i).val = C.τ u * C.τ (D.P i) := by
    rw [← map_mul,P,← hu i]
    exact (C.τ.apply_symm_apply (x i).val).symm
  have he : C.τ u = 0 := by
    apply zero_of_deleted C.lead (D.middle L B) _ ((C.within _ _ _).mpr hs)
    intro y hy
    rw [show D.F^D.a = D.P none from rfl,← hz none]
    exact (mem_supported'.mp (x none).property) y
      (fun hy' => (Finset.mem_sdiff.mp hy').2 (by
        let instDecidableEqExponent : DecidableEq (Exponent s l) := LinearOrder.toDecidableEq
        obtain ⟨x₀,h₀,rfl⟩ := Finset.mem_image.mp hy
        clear instDecidableEqExponent
        exact Finset.mem_image_of_mem _ h₀))
  funext i
  apply Subtype.ext
  rw [hz i,he,zero_mul]
  rfl

theorem equal_rank (B : ℕ) :
    finrank E (Rows E (C.retained B)) =
      finrank E (LinearMap.range (D.projection L B)) := by
  rw [rows_rank,Fintype.sum_option,C.retained_card]
  have he := D.image_rank C.hs C.hL B
  have hle := fit_card _ C.hs C.hL C.leading_bound B
  change (D.middle L B).card ≤ _ at hle
  simp only [retained,Finset.sum_const,Finset.card_univ,smul_eq_mul]
  rw [add_mul,one_mul] at he
  omega

def equivalence (B : ℕ) :
    Rows E (C.retained B) ≃ₗ[E] LinearMap.range (D.projection L B) :=
  LinearEquiv.ofBijective (C.retainedMap B) ⟨C.independent B,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (C.equal_rank B)).mp
      (C.independent B)⟩

abbrev Index (B : ℕ) := (i : Option J) × ↥(C.retained B i)

def imageBasis (B : ℕ) : Basis (C.Index B) E (LinearMap.range (D.projection L B)) :=
  (rowBasis E _).map (C.equivalence B)

theorem basis_element (B : ℕ) (i : Option J) (x : ↥(C.retained B i)) :
    (C.imageBasis B ⟨i,x⟩).val =
      algebraMap R₀ T₀ (C.τ.symm (single x.val 1)) • blocks D.b D.ζ i := by
  rw [imageBasis,Basis.map_apply]
  change (∑ j, algebraMap R₀ T₀ (C.τ.symm (rowBasis E (C.retained B) ⟨i,x⟩ j).val) •
    blocks D.b D.ζ j) = _
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _),rowBasis_apply,ite_eq_left rfl]
  intro j _ hji
  rw [rowBasis_apply,ite_eq_right hji,map_zero,map_zero,zero_smul]

end Chart
end RPH.Box.Data
