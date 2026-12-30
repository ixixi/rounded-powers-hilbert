module

public import RPH.Coeff
public import RPH.LocalProjection

@[expose] public section


/-! Simultaneous lifting of all coefficients and construction of the local charts. -/
noncomputable section
open scoped Classical
open Finset
namespace RPH.Coeff
variable {k J c h : ℕ} {X : ℝ} {A : Fin J → Fin k → ℝ}
  {K : Type} [Field K] [NumberField K]

structure Data (X : ℝ) (A : Fin J → Fin k → ℝ) (K : Type) [Field K] [NumberField K] where
  f : Frame (consecutive X (J + 1)) K
  x : K
  a : Fin J → Fin k → K
  large : 1 < X
  base : f.incl x = X
  lift : ∀ j i, f.incl (a j i) = A j i
  period : 0 < Rank.collapse f.incl x → 2 * Rank.collapse f.incl x ∣ f.M

theorem exists_data (hX : 1 < X) (ha : IsAlgebraic ℚ X)
    (hA : ∀ j i, IsAlgebraic ℚ (A j i)) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L), Nonempty (Data X A L) := by
  let T := Option (Fin J × Fin k)
  let b : T → ℝ := fun t => t.elim X (fun z => A z.1 z.2)
  have hb (t) : IsAlgebraic ℚ (b t) := by
    cases t with
    | none => exact ha
    | some z => exact hA _ _
  let e := Fintype.equivFin T
  obtain ⟨L,_,_,_,s,r,hr⟩ := Frame.field_of_algebraic (b ∘ e.symm) (fun _ => hb _)
  let x := r (e none)
  let a := fun j i => r (e (some (j,i)))
  have he : s x = X := by simpa [x,b] using hr (e none)
  have hL (j i) : s (a j i) = A j i := by simpa [a,b] using hr (e (some (j,i)))
  have hn : x ≠ 0 := by
    intro h
    rw [h,map_zero] at he
    have hh : (0 : ℝ) = X := by exact_mod_cast he
    exact (zero_lt_one.trans hX).ne hh
  let m := 2 * max 1 (Rank.collapse s x)
  have hm : 0 < m := Nat.mul_pos (by decide) (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
  obtain ⟨f,hf,_,hd⟩ := Frame.exists_with_lift s (consecutive X (J+1)) (fun i => x ^ (i.val+1))
    (by simp [he,consecutive]) (fun _ => pow_ne_zero _ hn) hm
  subst s
  refine ⟨L,inferInstance,inferInstance,⟨f,x,a,hX,he,hL,?_⟩⟩
  intro hp
  exact (show 2 * Rank.collapse f.incl x = m from by unfold m; rw [max_eq_right hp]) ▸ hd

namespace Data
variable (D : Data X A K)

theorem growth : 1 < ‖D.f.incl D.x‖ := by
  rw [D.base,Complex.norm_real,Real.norm_of_nonneg (zero_lt_one.trans D.large).le]
  exact D.large

theorem nonzero : D.x ≠ 0 := by
  have h := D.growth
  intro hx
  simp [hx] at h
  linarith

def monomial (j : Fin J) := (D.x ^ (j.val+1)) ^ D.f.M

def coefficient (c : ℕ) (j : Fin J) := (D.x ^ (j.val+1)) ^ c • D.a j

def seed (c : ℕ) (z : K) := ∑ j, if z = D.monomial j then D.coefficient c j else 0

theorem covers (σ : K ≃ₐ[ℚ] K) (j : Fin J) :
    ∃ v ∈ D.f.support, D.f.value v = σ (D.monomial j) := by
  obtain ⟨v,hv,he⟩ := D.f.covers σ j.castSucc
  rw [D.f.bases _ D.base] at he
  exact ⟨v,hv,he⟩

theorem in_support {z : K} (h : D.seed c z ≠ 0) : ∃ j, z = D.monomial j := by
  by_contra! hn
  exact h (by simp [seed,hn])

theorem orbit {i j : Fin J} {σ : K ≃ₐ[ℚ] K}
    (h : σ (D.monomial i) = D.monomial j) : i = j := by
  unfold monomial at h
  rw [← pow_mul,← pow_mul] at h
  exact Fin.ext (Nat.succ.inj (Nat.mul_right_cancel D.f.pos
    (Rank.power_exponents_eq _ D.growth σ h)))

theorem monomial_injective : Function.Injective D.monomial :=
  fun _ _ h => D.orbit (σ := AlgEquiv.refl) h

theorem seed_eq (c : ℕ) (j : Fin J) : D.seed c (D.monomial j) = D.coefficient c j := by
  rw [seed,sum_eq_single j]
  · simp
  · exact fun i _ h => ite_eq_right (D.monomial_injective.ne h.symm)
  · simp

theorem evaluates (c n : ℕ) (i : Fin k) :
    D.f.incl (∑ u ∈ D.f.support, D.f.value u ^ n * D.seed c (D.f.value u) i) =
      center X A (D.f.M*n+c) i := by
  have hsum (j : Fin J) :
      ∑ u ∈ D.f.support, (D.f.value u ^ n *
          (if D.f.value u = D.monomial j then D.coefficient c j else 0) i) =
        D.monomial j ^ n * D.coefficient c j i := by
    obtain ⟨v,hv,he⟩ := D.covers AlgEquiv.refl j
    change D.f.value v = D.monomial j at he
    rw [sum_eq_single_of_mem v hv]
    · rw [he,ite_eq_left rfl]
    · intro u _ hu
      rw [ite_eq_right (show D.f.value u ≠ D.monomial j from
        fun e => hu (D.f.value_injective (e.trans he.symm)))]
      simp
  simp only [seed,Finset.sum_apply,mul_sum]
  rw [sum_comm]
  simp_rw [hsum]
  rw [map_sum,center,Complex.ofReal_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [monomial,coefficient,Pi.smul_apply,smul_eq_mul,map_mul,map_pow,
    D.lift,D.base,Complex.ofReal_mul,Complex.ofReal_pow,pow_add,pow_mul]
  ring

def frame : LocalFrame (center X A) K where
  galois := D.f.galois
  incl := D.f.incl
  M := D.f.M
  pos := D.f.pos
  s := D.f.s
  g := D.f.g
  free := D.f.free
  support := D.f.support
  seed := D.seed
  covers := by
    intro c z hz σ
    obtain ⟨j,rfl⟩ := D.in_support hz
    exact D.covers σ j
  lift := D.evaluates

end Data
end RPH.Coeff
