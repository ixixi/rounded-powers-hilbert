module

public import RPH.Powers
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

@[expose] public section


/-! A subgroup of a power of the group of roots of unity is full
if and only if its annihilator consists of the divisible vectors. -/
noncomputable section
open scoped Classical
namespace RPH.Kummer
variable {s n : ℕ} {Ω : Type} [Field Ω]

abbrev Characters (s n : ℕ) (Ω : Type) [Field Ω] := Fin s → rootsOfUnity n Ω

def pairing (u : Fin s → ℤ) (x : Characters s n Ω) : Ωˣ :=
  ∏ i, (x i).val ^ u i

def character (H : Subgroup (Characters s n Ω)) (u : Fin s → ℤ) : H →* Ω where
  toFun x := pairing u x.val
  map_one' := by simp [pairing]
  map_mul' x y := by simp [pairing,mul_zpow,Finset.prod_mul_distrib]

theorem annihilator {ζ : Ωˣ} [NeZero n] (hz : IsPrimitiveRoot ζ n)
    (H : Subgroup (Characters s n Ω)) :
    H = ⊤ ↔ ∀ u : Fin s → ℤ, (∀ x ∈ H, pairing u x = 1) → ∃ v, u = n • v := by
  constructor
  · rintro rfl u h
    have hd (i : Fin s) : (n : ℤ) ∣ u i := by
      rw [← hz.zpow_eq_one_iff_dvd]
      let a : rootsOfUnity n Ω := ⟨ζ,hz.mem_rootsOfUnity⟩
      have h1 := h (fun j => if j = i then a else 1) (Subgroup.mem_top _)
      unfold pairing at h1
      rw [Finset.prod_eq_single i] at h1
      · simpa [a] using h1
      · intro j _ hji
        simp [hji]
      · simp
    choose v hv using hd
    exact ⟨v,funext fun i => by simpa [nsmul_eq_mul] using hv i⟩
  intro h
  let χ := fun (u : Fin s → Fin n) => character H (fun i => (u i).val)
  have inj : Function.Injective χ := by
    intro u v he
    obtain ⟨w,hw⟩ := h (fun i => ((u i).val : ℤ) - (v i).val) (by
      intro x hx
      have h1 := DFunLike.congr_fun he (⟨x,hx⟩ : H)
      unfold pairing
      simp only [zpow_sub,Finset.prod_mul_distrib,Finset.prod_inv_distrib, mul_inv_eq_one]
      exact Units.ext h1)
    ext i
    have hd : (n : ℤ) ∣ ((u i).val : ℤ) - (v i).val := by
      exact ⟨w i,by simpa [nsmul_eq_mul] using congrFun hw i⟩
    have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega)
    omega
  let := Fintype.ofFinite (rootsOfUnity n Ω)
  let := Fintype.ofFinite H
  apply H.eq_top_of_card_eq
  apply le_antisymm H.card_le_card_group
  have hm := ((linearIndependent_monoidHom H Ω).comp χ inj).fintype_card_le_finrank
  have hc := hz.card_rootsOfUnity'
  rw [Nat.card_eq_fintype_card] at hc
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fun,Fintype.card_fin] at hm
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_fun,hc]
  simpa using hm

end RPH.Kummer
