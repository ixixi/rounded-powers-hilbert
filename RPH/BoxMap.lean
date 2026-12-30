module

public import RPH.BoxSpace

@[expose] public section


/-! The actual field-valued map. The last block is indexed by none. -/
noncomputable section
open RPH.Laurent Module
open scoped Classical
namespace RPH.Box
variable {R T J Ω : Type} [CommRing R] [IsDomain R] [Field T] [Algebra R T]
  [IsFractionRing R T] [Field Ω] [Algebra T Ω] [Fintype J]

def blocks (b : Basis J T Ω) (ζ : Ω) : Option J → Ω
  | none => ζ
  | some j => b j

def relation (F : R) (a : ℕ) (A : J → R) : Option J → R
  | none => F^a
  | some j => -(A j)

theorem kernel_field (b : Basis J T Ω) (ζ : Ω) {F : R} (hF : Prime F)
    (a : ℕ) (A : J → R) (hA : ∃ j, ¬F ∣ A j)
    (hζ : algebraMap R T (F^a) • ζ = ∑ j, algebraMap R T (A j) • b j)
    (x : Option J → R) :
    (∑ i, algebraMap R T (x i) • blocks b ζ i) = 0 ↔
      ∃ u, ∀ i, x i = u * relation F a A i := by
  let φ := algebraMap R T
  have hφ : Function.Injective φ := IsFractionRing.injective R T
  have hne : φ (F^a) ≠ 0 := (map_ne_zero_iff φ hφ).mpr (pow_ne_zero _ hF.ne_zero)
  have hsum : φ (F^a) • (∑ i, φ (x i) • blocks b ζ i) =
      ∑ j, φ (F^a*x (some j) + x none*A j) • b j := by
    rw [Fintype.sum_option,smul_add,smul_comm (φ _) (φ _)]
    change φ (x none) • (algebraMap R T (F^a) • ζ) + _ = _
    rw [hζ,add_comm,Finset.smul_sum,Finset.smul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [blocks,smul_smul,map_add,map_mul,add_smul,φ]
  have hcoords : (∑ i, algebraMap R T (x i) • blocks b ζ i) = 0 ↔
      ∀ j, F^a*x (some j) + x none*A j = 0 := by
    constructor
    · intro h j
      rw [show (∑ i, φ (x i) • blocks b ζ i) = 0 from h,smul_zero] at hsum
      exact hφ ((Fintype.linearIndependent_iff.mp b.linearIndependent _ hsum.symm j).trans
        (map_zero φ).symm)
    · intro h
      simp only [h,map_zero,zero_smul,Finset.sum_const_zero] at hsum
      exact (smul_eq_zero.mp hsum).resolve_left hne
  rw [hcoords,denominator_kernel hF a A hA (fun j => x (some j)) (x none)]
  constructor
  · rintro ⟨u,hn,hj⟩
    refine ⟨u,fun i => ?_⟩
    cases i with
    | none => exact hn.trans (mul_comm _ _)
    | some i => simpa only [relation,mul_neg] using hj i
  · rintro ⟨u,hu⟩
    exact ⟨u,(hu none).trans (mul_comm _ _),fun j => by
      simpa only [relation,mul_neg] using hu (some j)⟩

section Laurent
variable {s l L B : ℕ} {E : Type} [Field E]
local notation "R₀" => RingOf E s l
local notation "T₀" => FractionRing (RingOf E s l)
variable [Algebra (FractionRing (RingOf E s l)) Ω] [Algebra E Ω] [IsScalarTower E (FractionRing (RingOf E s l)) Ω]

def eval (b : Basis J T₀ Ω) (ζ : Ω) :
    (Option J → R₀) →ₗ[E] Ω where
  toFun f := ∑ i, algebraMap R₀ T₀ (f i) • blocks b ζ i
  map_add' f g := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' c f := by
    change (∑ i, algebraMap R₀ T₀ (c • f i) • blocks b ζ i) =
      c • (∑ i, algebraMap R₀ T₀ (f i) • blocks b ζ i)
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def c (f i),map_mul,← IsScalarTower.algebraMap_apply E R₀ T₀,
      mul_smul,IsScalarTower.algebraMap_smul]

abbrev domain (E J : Type) [Field E] (S : Finset (Exponent s l)) :=
  Rows E (fun _ : Option J => S)

def boxMap (b : Basis J T₀ Ω) (ζ : Ω) (S : Finset (Exponent s l)) :
    domain E J S →ₗ[E] Ω :=
  (eval b ζ).comp (LinearMap.pi fun i =>
    (AddMonoidAlgebra.supported E E (↑S : Set (Exponent s l))).subtype.comp
      (LinearMap.proj i))

theorem kernel_box (b : Basis J T₀ Ω) (ζ : Ω) {F : R₀} (hF : Prime F)
    (a : ℕ) (A : J → R₀) (hA : ∃ j, ¬F ∣ A j)
    (hζ : algebraMap R₀ T₀ (F^a) • ζ = ∑ j, algebraMap R₀ T₀ (A j) • b j)
    (S : Finset (Exponent s l)) (x : domain E J S) :
    boxMap b ζ S x = 0 ↔ ∃ u, ∀ i, (x i).val = u * relation F a A i :=
  kernel_field b ζ hF a A hA hζ (fun i => (x i).val)

end Laurent
end RPH.Box
