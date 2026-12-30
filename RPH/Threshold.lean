module

public import RPH.Above
public import RPH.Rank

@[expose] public section


/-! Exceptional powers, the arithmetic rank formula and the two sides of the
threshold. The remaining inputs include the identification of the group rank
and the general-fiber calculation below it. -/
noncomputable section
open scoped Classical
namespace RPH
variable {k : ℕ} {K : Type} [Field K] [NumberField K]

/-- The conjugate test in a fixed Galois number field, with the distinguished
embedding understood to send x to a real number greater than one. -/
def Exceptional (s : K →ₐ[ℚ] ℂ) (x : K) (n : ℕ) : Prop :=
  0 < n ∧ IsIntegral ℤ (x^n) ∧
   ∀ σ : K ≃ₐ[ℚ] K, σ (x^n) ≠ x^n → ‖s (σ (x^n))‖ ≤ 1

theorem exceptional_iff (s : K →ₐ[ℚ] ℂ) {x : K} (hx : x ≠ 0) (n : ℕ) :
    Exceptional s x n ↔ 0 < n ∧ IsIntegral ℤ x ∧ Rank.collapse s x ∣ n := by
  constructor
  · rintro ⟨hn,hi,h⟩
    exact ⟨hn,IsIntegral.of_pow hn hi,(Rank.single_growing_power s hx hn).mpr h⟩
  · rintro ⟨hn,hi,h⟩
    exact ⟨hn,hi.pow _,(Rank.single_growing_power s hx hn).mp h⟩

theorem least_exceptional (s : K →ₐ[ℚ] ℂ) {x : K} (hx : x ≠ 0)
    (hi : IsIntegral ℤ x) (hp : 0 < Rank.collapse s x) :
    IsLeast {n | Exceptional s x n} (Rank.collapse s x) := by
  refine ⟨(exceptional_iff s hx _).mpr ⟨hp,hi,dvd_refl _⟩, ?_⟩
  intro n hn
  obtain ⟨hn,_,hd⟩ := (exceptional_iff s hx _).mp hn
  exact Nat.le_of_dvd hn hd

def conjugateRank (s : K →ₐ[ℚ] ℂ) (β : K) : ℕ :=
  let p := minpoly ℚ β
  if ∃ σ : K ≃ₐ[ℚ] K, ‖s (σ β)‖ = 1 then p.natDegree / 2
  else if IsIntegral ℤ β⁻¹ then p.natDegree - 1 else p.natDegree

def BelowThreshold (s : K →ₐ[ℚ] ℂ) (x : K) (k : ℕ) : Prop :=
  ∀ h, IsLeast {n | Exceptional s x n} h → k < conjugateRank s (x^h)

theorem below_iff (s : K →ₐ[ℚ] ℂ) {x : K} (hx : x ≠ 0) :
    BelowThreshold s x k ↔
      (IsIntegral ℤ x → 0 < Rank.collapse s x → k < conjugateRank s (x^Rank.collapse s x)) := by
  refine ⟨fun h hi hp => h _ (least_exceptional s hx hi hp), ?_⟩
  intro h n hn
  obtain ⟨hn',hi,hd⟩ := (exceptional_iff s hx n).mp hn.1
  have hp := Nat.pos_of_dvd_of_pos hd hn'
  rw [hn.unique (least_exceptional s hx hi hp)]
  exact h hi hp

namespace Frame
variable {X : ℝ} (f : Frame (consecutive X k) K)

theorem bases (x : K) (he : f.incl x = X) :
    f.b = (fun i => x ^ (i.val+1)) := by
  funext i
  apply f.incl.injective
  simp [f.lift,he,consecutive]

theorem infinity (hX : 1 < X) {x : K} (he : f.incl x = X)
    (hinf : ¬IsIntegral ℤ x ∨ Rank.collapse f.incl x = 0) : f.Good := by
  have hx : 1 < ‖f.incl x‖ := by
    rw [he, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    exact hX
  intro c _ d π hπ _ hk
  apply geometric_of_full π hπ hk
  change f.W c = ⊤
  unfold W
  rw [f.bases x he]
  rcases hinf with h | h
  · have hni : ¬ IsIntegral ℤ X := by
      intro hi
      apply h
      apply (isIntegral_algHom_iff (f.incl.restrictScalars ℤ) f.incl.injective).mp
      change IsIntegral ℤ (f.incl x)
      rw [he]
      exact (isIntegral_algebraMap_iff (A := ℝ)).mpr hi
    exact differences_full f.incl _ (consecutive X k) (by simp [he,consecutive])
      (fun i => one_lt_pow₀ hX (Nat.succ_ne_zero _))
      (fun i j h => Fin.ext (Nat.succ.inj ((pow_right_strictMono₀ hX).injective h)))
      (fun i hi => hni (IsIntegral.of_pow (Nat.succ_pos i.val) hi)) f.pos c
  · exact Rank.infinite_quotient f.incl hx h f.pos c (fun i => i.val + 1)
      (fun i => Nat.succ_pos _) (fun _ _ h => Fin.ext (Nat.succ.inj h))

theorem zero_difference (hX : 1 < X) {x : K} (he : f.incl x = X)
    (hi : IsIntegral ℤ x) (hM : Rank.collapse f.incl x ∣ f.M) : f.W 0 = ⊥ := by
  have hx : 1 < ‖f.incl x‖ := by
    rw [he, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    exact hX
  unfold W
  rw [f.bases x he]
  ext z
  rw [Rank.differences_iff _ hx hi f.pos hM,Submodule.mem_bot]
  simp [funext_iff]

/-- Geometric input only for the residues with fewer surviving coordinates
than the rank, at every positive common power. -/
def SmallFibres (h r : ℕ) : Prop :=
  ∀ c < f.M, k / (h / Nat.gcd h c) < r →
    ∀ d (π : (Fin k → K) →ₗ[K] (Fin d → K)), Function.Surjective π →
      RationalProjection π → LinearMap.ker π = f.W c →
      ∀ N, 1 ≤ N → RegularMap (f.pullback π c N)

theorem threshold_geometry (hX : 1 < X) (hk : 0 < k) {x : K} (he : f.incl x = X)
    (hcase : IsIntegral ℤ x → 0 < Rank.collapse f.incl x →
      Rank.collapse f.incl x ∣ f.M ∧
      f.s = conjugateRank f.incl (x^Rank.collapse f.incl x) ∧
      f.SmallFibres (Rank.collapse f.incl x) f.s) :
    BelowThreshold f.incl x k ↔ f.Good := by
  have hx : x ≠ 0 := by
    intro hx
    rw [hx,map_zero] at he
    have h : (0 : ℝ) = X := by exact_mod_cast he
    linarith
  rw [below_iff _ hx]
  constructor
  · intro hb
    by_cases hi : IsIntegral ℤ x
    · by_cases hp : 0 < Rank.collapse f.incl x
      · obtain ⟨_,hr,hfib⟩ := hcase hi hp
        have hlt := hb hi hp
        rw [← hr] at hlt
        exact fun c hc => hfib c hc (Rank.below (h := Rank.collapse f.incl x) hlt c).2
      · exact f.infinity hX he (.inr (Nat.eq_zero_of_not_pos hp))
    · exact f.infinity hX he (.inl hi)
  · intro hg hi hp
    obtain ⟨hM,hr,_⟩ := hcase hi hp
    rw [← hr]
    apply lt_of_not_ge
    intro hle
    exact f.above hk (fun i => one_lt_pow₀ hX (Nat.succ_ne_zero _))
      (f.zero_difference hX he hi hM) hle hg

theorem threshold_reduction (hX : 1 < X) (hk : 0 < k) {x : K} (he : f.incl x = X)
    (hcase : IsIntegral ℤ x → 0 < Rank.collapse f.incl x →
      Rank.collapse f.incl x ∣ f.M ∧
      f.s = conjugateRank f.incl (x^Rank.collapse f.incl x) ∧
      f.SmallFibres (Rank.collapse f.incl x) f.s)
    (him : f.ImageThin) (hd : ThinDescent k)
    (hreg : f.Good → RegularSpecializations (consecutive X k))
    (hroot : f.Good → RootExclusion (consecutive X k))
    (hr : ∀ B D, 1 ≤ B → 1 ≤ D → ResolventConstruction k B D)
    {z : ℕ → Fin k → ℤ} (hz : BoundedRounding (consecutive X k) z) :
    (BelowThreshold f.incl x k ↔ PolyUH ℚ z) ∧
    (PolyUH ℚ z ↔ Uniform (consecutive X k)) ∧
    (Uniform (consecutive X k) → AllPolyUH z) := by
  obtain ⟨h₁,h₂⟩ := f.tuple_reduction him hd hreg hroot hr hz
  exact ⟨(f.threshold_geometry hX hk he hcase).trans h₁,h₂⟩

end Frame
end RPH
