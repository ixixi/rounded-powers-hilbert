module

public import RPH.Torus

@[expose] public section


/-! Explicit rank-one torus for consecutive powers of a rational base. -/
noncomputable section
open Multiplicative
namespace RPH.RationalFrame

variable {k : ℕ}

def character (q : ℚ) (hq : 1 < q) : Multiplicative (Fin 1 → ℤ) →* ℚˣ where
  toFun z := (Units.mk0 q (by linarith)) ^ (z.toAdd 0)
  map_one' := zpow_zero _
  map_mul' x y := zpow_add _ _ _

theorem character_apply (q : ℚ) (hq : 1 < q) (z : Multiplicative (Fin 1 → ℤ)) :
    (character q hq z : ℚ) = q ^ (z.toAdd 0) := by
  rw [character,MonoidHom.coe_mk,OneHom.coe_mk,Units.val_zpow_eq_zpow_val,Units.val_mk0]

theorem free (q : ℚ) (hq : 1 < q) : Function.Injective (character q hq) := by
  intro x y e
  have h := congrArg Units.val e
  rw [character_apply,character_apply] at h
  have eq := (zpow_right_strictMono₀ hq).injective h
  apply toAdd.injective
  funext i
  rw [Fin.eq_zero i]
  exact eq

def exponent (i : Fin k) : Fin 1 → ℤ := fun _ => (i.val+1 : ℕ)

theorem covers (q : ℚ) (hq : 1 < q) (σ : ℚ ≃ₐ[ℚ] ℚ) (i : Fin k) :
    (character q hq (ofAdd (exponent i)) : ℚ) = σ ((q ^ (i.val+1)) ^ 1) := by
  have e (x : ℚ) : σ x = x := σ.commutes x
  rw [character_apply,e,pow_one]
  exact zpow_natCast q (i.val+1)

theorem generated (q : ℚ) (hq : 1 < q) (hk : 0 < k) :
    (character q hq).range = Subgroup.closure
      {x : ℚˣ | ∃ (σ : ℚ ≃ₐ[ℚ] ℚ) (i : Fin k), (x : ℚ) = σ ((q ^ (i.val+1)) ^ 1)} := by
  apply le_antisymm
  · rintro _ ⟨z,rfl⟩
    apply Subgroup.zpow_mem
    apply Subgroup.subset_closure
    exact ⟨AlgEquiv.refl,⟨0,hk⟩,by simp⟩
  · apply (Subgroup.closure_le _).mpr
    rintro x ⟨σ,i,hi⟩
    exact ⟨ofAdd (exponent i),Units.ext ((covers q hq σ i).trans hi.symm)⟩

def frame (q : ℚ) (hq : 1 < q) (hk : 0 < k) : Frame (consecutive (q:ℝ) k) ℚ where
  incl := Algebra.ofId ℚ ℂ
  b := fun i => q ^ (i.val+1)
  lift := by intro i; simp [consecutive]
  M := 1
  pos := by decide
  s := 1
  g := character q hq
  free := free q hq
  generated := generated q hq hk
  support := Finset.univ.image (exponent (k := k))
  covers := by
    intro σ i
    exact ⟨exponent i,Finset.mem_image_of_mem _ (Finset.mem_univ _),covers q hq σ i⟩

theorem rational_good (q : ℚ) (hq : 1 < q) (hd : q.den ≠ 1) (hk : 0 < k) :
    (frame q hq hk).Good :=
  Frame.good_rational q hq hd (fun i : Fin k => i.val+1) (fun _ => Nat.succ_pos _)
    (fun _ _ e => Fin.ext (Nat.succ.inj e)) _

def threeHalves : Frame (consecutive (3/2) 5) ℚ := by
  simpa using frame (3/2) (by norm_num) (by decide : 0 < 5)

theorem good : threeHalves.Good := Frame.good_three_halves threeHalves

end RPH.RationalFrame
