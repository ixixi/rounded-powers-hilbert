module

public import RPH.LocalSmall
public import RPH.LocalInput

@[expose] public section


/-! A bounded window at all times and for all integer vectors gives
only finitely many shifts. -/
noncomputable section
open NumberField IsDedekindDomain
open scoped Classical
namespace RPH
variable {k d : ℕ} {K : Type} [Field K] [NumberField K]

variable {a : ℕ → Fin k → ℝ}

theorem window_cover (a : ℕ → Fin k → ℝ) (C : ℝ) :
    ∃ S : Set (ℕ → Fin k → ℤ), S.Finite ∧ (∀ z ∈ S, BoundedRoundingAt a z) ∧
      ∀ m (x : Fin k → ℤ), (∀ i, |(x i : ℝ) - a m i| ≤ C) → ∃ z ∈ S, z m = x := by
  obtain ⟨B,hB⟩ := boundedRoundingAt_floor a
  obtain ⟨d,hd⟩ := exists_int_gt (C+B)
  let T : Set (Fin k → ℤ) := Set.pi Set.univ (fun _ => Set.Icc (-d) d)
  let Z (v : Fin k → ℤ) := fun m => floorSeqAt a m + v
  have ht : T.Finite := Set.Finite.pi (fun _ => Set.finite_Icc _ _)
  refine ⟨Z '' T,ht.image Z,?_,?_⟩
  · rintro _ ⟨v,_,rfl⟩
    obtain ⟨D,hD⟩ := Finite.exists_le (fun i => |((v i : ℤ) : ℝ)|)
    refine ⟨B+D,fun m i => ?_⟩
    simp only [Z,Pi.add_apply,Int.cast_add,add_sub_right_comm]
    exact (abs_add_le ..).trans (add_le_add (hB m i) (hD i))
  intro m x hx
  refine ⟨_,⟨x - floorSeqAt a m,?_,rfl⟩,by simp [Z]⟩
  intro i _
  have he : |(x i : ℝ) - (floorSeqAt a m i : ℝ)| < d := by
    apply lt_of_le_of_lt _ hd
    exact (abs_sub_le _ (a m i) _).trans (add_le_add (hx i)
      (by rw [abs_sub_comm]; exact hB m i))
  rw [abs_lt] at he
  simp only [Pi.sub_apply,Set.mem_Icc]
  exact_mod_cast (show -(d : ℝ) ≤ (x i : ℝ) - (floorSeqAt a m i : ℝ) ∧
    (x i : ℝ) - (floorSeqAt a m i : ℝ) ≤ d from ⟨he.1.le,he.2.le⟩)

namespace LocalSmall
open RPH.LocalProjection
variable (f : LocalFrame a K) {π : (Fin k → K) →ₗ[K] (Fin d → K)} {c : ℕ}

theorem finite_window (hk : LinearMap.ker π = f.W c) (hp : Frame.RationalProjection π)
    (C : ℝ) :
    ∃ S : Set (Fin d → ℚ), S.Finite ∧ ∀ n (x : Fin k → ℤ),
      (∀ i, |(x i : ℝ) - a (f.M*n+c) i| ≤ C) → ∃ b ∈ S,
        π (fun j => (x j : K)) = f.projectedValue π c n + (fun j => algebraMap ℚ K (b j)) := by
  obtain ⟨T,hT,hb,ht⟩ := window_cover a C
  let B (z) := Set.range (rationalShift f hk hp z)
  refine ⟨⋃ z ∈ T, B z,hT.biUnion fun z hz => rational_finite f hk hp (hb z hz),?_⟩
  intro n x hx
  obtain ⟨z,hz,rfl⟩ := ht _ _ hx
  refine ⟨_,Set.mem_iUnion₂.mpr ⟨z,hz,Set.mem_range_self n⟩,?_⟩
  funext j
  rw [Pi.add_apply,rationalShift_eq,LocalFrame.shift,Pi.sub_apply,add_sub_cancel]

end LocalSmall

theorem LocalInput.finite_window (P : LocalInput k K)
    {π : (Fin k → K) →ₗ[K] (Fin d → K)} (hk : LinearMap.ker π = P.W)
    (hp : Frame.RationalProjection π) {M c : ℕ}
    (h : BoundedDiff (fun n => a (M*n+c)) P.center) (C : ℝ) :
    ∃ S : Set (Fin d → ℚ), S.Finite ∧ ∀ n (x : Fin k → ℤ),
      (∀ i, |(x i : ℝ) - a (M*n+c) i| ≤ C) → ∃ b ∈ S,
        π (fun j => (x j : K)) = P.frame.projectedValue π 0 n + (fun j => algebraMap ℚ K (b j)) := by
  obtain ⟨D,hD⟩ := P.window h C
  obtain ⟨S,hS,hb⟩ := LocalSmall.finite_window P.frame (hk.trans P.frame_W.symm) hp D
  refine ⟨S,hS,fun n x hx => hb n x ?_⟩
  change ∀ i, |(x i : ℝ) - P.center (1*n+0) i| ≤ D
  rw [one_mul,add_zero]
  exact hD n x hx

end RPH
