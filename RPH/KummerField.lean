module

public import RPH.KummerAction

@[expose] public section


/-! Counting embeddings of the actual field of roots. -/
noncomputable section
open scoped Classical
open Multiplicative
namespace RPH.Kummer
variable {s n : ℕ} {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω]
    {ζ : L} {t : Lattice s →* Lˣ} {r : Fin s → Ωˣ}

def rootField (L : Type) [Field L] [Algebra L Ω] (r : Fin s → Ωˣ) : IntermediateField L Ω :=
  IntermediateField.adjoin L (Set.range fun i => (r i : Ω))

theorem restriction_eq [NeZero n] (hz : IsPrimitiveRoot ζ n) (hr : lifted t r n)
    (σ τ : Gal(Ω/L)) :
    representation hz hr σ = representation hz hr τ ↔
    σ.toAlgHom.comp (rootField L r).val = τ.toAlgHom.comp (rootField L r).val := by
  have eq (i) : representation hz hr σ i = representation hz hr τ i ↔
      σ (r i) = τ (r i) := by
    rw [← Subtype.val_inj]
    change act σ (r i) / r i = act τ (r i) / r i ↔ _
    rw [div_left_inj, ← Units.val_inj]
    rfl
  constructor
  · intro h
    apply IntermediateField.adjoin_algHom_ext L
    rintro _ ⟨i,rfl⟩
    exact (eq i).mp (congrFun h i)
  intro h
  funext i
  exact (eq i).mpr (DFunLike.congr_fun h
    (⟨r i, IntermediateField.subset_adjoin L _ ⟨i,rfl⟩⟩ : rootField L r))

theorem degree [NeZero n] [IsAlgClosed Ω] [IsGalois L Ω] (hz : IsPrimitiveRoot ζ n)
    (hr : lifted t r n) :
    Nat.card (representation hz hr).range = Module.finrank L (rootField L r) := by
  let I := rootField L r
  let e (f : I →ₐ[L] Ω) : Gal(Ω/L) :=
    AlgEquiv.ofBijective (f.liftNormal Ω) (AlgHom.normal_bijective L Ω Ω _)
  have extend (f : I →ₐ[L] Ω) : (e f).toAlgHom.comp I.val = f := by
    ext x
    exact f.liftNormal_commutes Ω x
  let Φ := (representation hz hr).rangeRestrict ∘ e
  have hf : Function.Bijective Φ := by
    constructor
    · intro f g h
      have h1 := (restriction_eq hz hr (e f) (e g)).mp (congrArg Subtype.val h)
      exact (extend f).symm.trans (h1.trans (extend g))
    rintro ⟨_,σ,rfl⟩
    refine ⟨σ.toAlgHom.comp I.val,Subtype.ext ?_⟩
    exact (restriction_eq hz hr _ σ).mpr (extend _)
  have : FiniteDimensional L I := by
    unfold I rootField
    apply IntermediateField.finiteDimensional_adjoin
    exact fun x _ => Algebra.IsIntegral.isIntegral x
  rw [← Nat.card_eq_of_bijective Φ hf]
  exact AlgHom.natCard_of_splits L I Ω (fun _ => IsAlgClosed.splits _)

theorem criterion [NeZero n] [IsAlgClosed Ω] [IsGalois L Ω] (hz : IsPrimitiveRoot ζ n)
    (hr : lifted t r n) :
    Module.finrank L (rootField L r) = n^s ↔ KummerTest t n := by
  have hz' := hz.map_of_injective (algebraMap L Ω).injective
  have hc : Nat.card (Characters s n Ω) = n ^ s := by
    unfold Characters
    rw [Nat.card_pi]
    simp only [hz'.card_rootsOfUnity,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  rw [← degree hz hr,← hc,← full_iff hz hr]
  refine ⟨Subgroup.eq_top_of_card_eq _,fun h => ?_⟩
  rw [h]
  exact Nat.card_congr Subgroup.topEquiv.toEquiv

variable (C : Type) [Field C] [IsAlgClosed C] [CharZero C] [Algebra C L]
  [CharZero L]

omit [CharZero L] in
theorem roots_exist (t : Lattice s →* Lˣ) (n : ℕ) (hn : 0 < n) :
    ∃ r : Fin s → (AlgebraicClosure L)ˣ, lifted t r n := by
  choose y hy using fun i : Fin s => IsAlgClosed.exists_pow_nat_eq
    (algebraMap L (AlgebraicClosure L) ↑(t (ofAdd (Pi.single i 1)))) hn
  have h (i) : y i ≠ 0 := by
    intro he
    have h1 := hy i
    rw [he,zero_pow hn.ne'] at h1
    exact (t (ofAdd (Pi.single i 1))).ne_zero ((map_eq_zero_iff _ (algebraMap L (AlgebraicClosure L)).injective).mp h1.symm)
  exact ⟨fun i => Units.mk0 _ (h i),hy⟩

def maximal (t : Lattice s →* Lˣ) (n : ℕ) :=
  ∀ r : Fin s → (AlgebraicClosure L)ˣ, lifted t r n →
    Module.finrank L (rootField L r) = n^s

include C in
theorem maximal_iff (t : Lattice s →* Lˣ) {n : ℕ} (hn : 0 < n) :
    maximal t n ↔ KummerTest t n := by
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot C n
  have hz := hζ.map_of_injective (algebraMap C L).injective
  refine ⟨fun h => ?_,fun h _ hr => (criterion hz hr).mpr h⟩
  obtain ⟨r,hr⟩ := roots_exist t n hn
  exact (criterion hz hr).mp (h _ hr)

include C in
theorem finite (t : Lattice s →* Lˣ) (v : Lˣ →* Lattice s)
    (A : Matrix (Fin s) (Fin s) ℤ) (hA : A.det ≠ 0)
    (hv : ∀ u, v (t (ofAdd u)) = ofAdd (A.mulVec u)) :
    (∀ n : ℕ, 0 < n → maximal t n) ↔
    (∀ p ∈ A.det.natAbs.primeFactors, KummerTest t p) := by
  rw [← finite_kummer_test C t v A hA hv]
  exact forall_congr' fun _ => forall_congr' fun hn => maximal_iff C t hn

end RPH.Kummer
