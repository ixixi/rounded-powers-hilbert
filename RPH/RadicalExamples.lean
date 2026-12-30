module

public import RPH.RadicalSix
public import RPH.RadicalFull
public import RPH.RadicalFixed
public import RPH.JointRealFive
public import RPH.EdgeInfinite

@[expose] public section


/-! The two quintics at q = (3/2)^m. -/
noncomputable section
open Polynomial Equiv Filter RPH.Groups
namespace RPH.Radical

theorem geometric_by_radicals {q : ℚ} (hq : q ≠ 0) {d : ℕ} (z : ℂ)
    (hz : aeval z (geometric d q) = 0) : z ∈ solvableByRad ℚ ℂ := by
  obtain ⟨ξ,hξ,-,rfl⟩ := (geometric_root_iff (d := d) hq z).mp
    (mem_rootSet.mpr ⟨geometric_ne_zero _ _,hz⟩)
  apply mul_mem ((solvableByRad ℚ ℂ).algebraMap_mem q)
  exact solvableByRad.rad_mem (Nat.succ_ne_zero d) (by rw [hξ]; exact one_mem _)

theorem split_before (m : ℕ) :
    let q := ((3:ℚ)/2)^m
    let p := monicFamily (fun i : Fin 5 => (splitFive i:ℚ)*q^(i.val+1))
    p.Splits ∧ Nat.card p.Gal = 1 := by
  have h := Joint.splitFive_rational m
  let := Gal.uniqueGalOfSplits _ h
  exact ⟨h,Nat.card_unique⟩

theorem full_space {K : Type} [Field K] [NumberField K]
    (g : Frame (consecutive (3/2) 5) K) (c : ℕ) : g.W c = ⊤ := by
  have h : 1 < (3:ℝ)/2 := by norm_num
  refine differences_full g.incl g.b _ g.lift ?_ ?_ ?_ g.pos c
  · exact fun i => one_lt_pow₀ h (Nat.succ_ne_zero i.val)
  · exact fun i j he => Fin.ext (Nat.succ.inj ((pow_right_strictMono₀ h).injective he))
  · exact fun i => Edge.three_halves.1 _ (Nat.succ_pos i.val)

theorem generic_monic :
    let p := generic (monicFamily (MvPolynomial.X : Fin 5 → Params 5 ℚ))
    p.natDegree = 5 ∧ p.Separable ∧ Full p ∧ Nonempty (p.Gal ≃* Perm (Fin 5)) := by
  obtain ⟨hd,hs,hf⟩ := generic_full_aux (Fintype.card_fin 5)
    (MvPolynomial.X : Fin 5 → Params 5 ℚ) (RingEquiv.refl _) (fun _ => rfl)
  rw [← generic_degree] at hd
  exact ⟨hd,hs,hf,group_of_full hd hs hf⟩

/-- Both families use the floor of each coefficient, including negative entries. -/
theorem rounded_quintics (u : Uniform (consecutive (3/2) 5)) :
    ∀ᶠ m : ℕ in atTop,
      Quintic (rationalFamily (fun i : Fin 5 => ⌊((3:ℝ)/2)^((i.val+1)*m)⌋)) ∧
      Quintic (rationalFamily (fun i : Fin 5 =>
        ⌊(splitFive i:ℝ)*((3:ℝ)/2)^((i.val+1)*m)⌋)) ∧
      DistinctRealRoots (fun i : Fin 5 => ⌊(splitFive i:ℝ)*((3:ℝ)/2)^((i.val+1)*m)⌋) := by
  filter_upwards [Groups.quintics u,split_five_real (show 1 < (3:ℝ)/2 by norm_num)]
    with m hm hr
  exact ⟨quintic hm.1,quintic hm.2,by simp only [pow_mul]; exact hr⟩

theorem powers (m j : ℕ) :
    ((((3:ℚ)/2)^m:ℚ):ℝ)^j = ((3:ℝ)/2)^(j*m) := by
  rw [Nat.mul_comm, pow_mul]
  push_cast
  rfl

/-- The change in splitting fields and root solvability, with the original parameter q. -/
theorem transition (u : Uniform (consecutive (3/2) 5)) :
    ∀ᶠ m : ℕ in atTop,
      let q := ((3:ℚ)/2)^m
      let p := geometric 5 q
      let v := fun i : Fin 5 => ⌊(q:ℝ)^(i.val+1)⌋
      let w := fun i : Fin 5 => ⌊(splitFive i:ℝ)*(q:ℝ)^(i.val+1)⌋
      IsSplittingField ℚ (IntermediateField.adjoin ℚ {sqrtMinusThree}) p ∧
      Module.finrank ℚ p.SplittingField = 2 ∧ Nonempty (p.Gal ≃* Multiplicative (ZMod 2)) ∧
      (∀ z : ℂ, aeval z p = 0 → z ∈ solvableByRad ℚ ℂ) ∧
      (∀ i : Fin 5, |(v i:ℝ) - (q:ℝ)^(i.val+1)| / (q:ℝ)^(i.val+1) <
        ((2:ℝ)/3)^((i.val+1)*m)) ∧
      Quintic (rationalFamily v) ∧ Quintic (rationalFamily w) ∧ DistinctRealRoots w := by
  filter_upwards [rounded_quintics u] with m hm
  obtain ⟨h₁,h₂,h₃⟩ := unrounded m
  refine ⟨h₁,h₂,h₃,fun z => geometric_by_radicals (by positivity) z,?_,?_⟩
  · intro i
    simp only [powers]
    exact relative_error _ _
  · simp only [powers]
    exact hm

end RPH.Radical
