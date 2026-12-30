module

public import RPH.BoundaryWitness

@[expose] public section


/-! The rational thin set of square times at and above the finite threshold. -/
noncomputable section
open scoped Classical
open RPH.Covers
namespace RPH.Boundary
variable {k r h : ℕ} {K : Type} [Field K] [NumberField K]
    {X : ℝ} {x : K} {z : ℕ → Fin k → ℤ}

def Occurs (f : Frame (consecutive X r) K) (h : ℕ) (le : r ≤ k)
    (x : K) (b : Fin r → K) (z : ℕ → Fin k → ℤ) (n : ℕ) : Prop :=
  Even n ∧ first le (z (2*h*n)) ∈ f.imageSet (idMap K r) 0 2 b ∧
  ∀ i : Fin r, (first le (z (2*h*n)) i : K) =
    b i + ∑ γ : (minpoly ℚ (x^h)).rootSet K, (γ.val^n)^(2*(i.val+1))

theorem subsequence (f : Frame (consecutive X r) K) (le : r ≤ k) (hr : 0 < r)
    (hX : 1 < X) (he : f.incl x = X) (hi : IsIntegral ℤ x)
    (hh : h = Rank.collapse f.incl x) (hp : 0 < h) (hm : 2*h ∣ f.M)
    (hs : f.s = r) (hz : BoundedRounding (consecutive X k) z) :
    ∃ b : Fin r → K, PolyThin ℚ (first le ⁻¹' f.imageSet (idMap K r) 0 2 b) ∧
      {n | Occurs f h le x b z n}.Infinite := by
  have hd : Rank.collapse f.incl x ∣ f.M := hh ▸ dvd_trans (dvd_mul_left _ _) hm
  let w := fun m => first le (z m)
  have hw : BoundedRounding (consecutive X r) w := by
    obtain ⟨C,hC⟩ := hz
    exact ⟨C,fun m i => hC m (Fin.castLE le i)⟩
  obtain ⟨b,hb,hb'⟩ := fixed_image f (hs.symm ▸ hr) hs.le (f.zero_difference hX he hi hd) hw
  obtain ⟨t,ht⟩ := hm
  let q := 2*t
  have heq : f.M = h * q := by rw [ht]; unfold q; ring
  have hpos : 0 < q := Nat.pos_of_dvd_of_pos (show q ∣ f.M from ⟨h,heq.trans (mul_comm _ _)⟩) f.pos
  obtain ⟨T,hT,hTe,hTj⟩ := unbounded_even hb' hpos (even_two_mul t)
  refine ⟨b,cylinder le hb,hT.mono fun n hn => ⟨hTe n hn,?_⟩⟩
  obtain ⟨j,⟨hjb,hjw⟩,rfl⟩ := hTj n hn
  have hmj : 2*h*(q*j) = f.M*(j*2) := by rw [heq]; ring
  rw [hmj]
  refine ⟨hjw,fun i => ?_⟩
  have hij := congrFun hjb i
  rw [Frame.shift,Pi.sub_apply,projection f hX hr he hi hh hp heq] at hij
  exact sub_eq_iff_eq_add.mp hij

theorem actual (f : Frame (consecutive X r) K) (le : r ≤ k) (hr : 0 < r)
    (hX : 1 < X) (he : f.incl x = X) (hi : IsIntegral ℤ x)
    (hh : h = Rank.collapse f.incl x) (hp : 0 < h) (hm : 2*h ∣ f.M)
    (hs : f.s = r) (hz : BoundedRounding (consecutive X k) z) :
    ∃ b : Fin r → K, ∃ T : Set (Fin k → ℚ), GeometricThin ℚ T ∧
      degree 2 (translated f b) ∧
      {n | Occurs f h le x b z n ∧ coords ℚ (z (2*h*n)) ∈ T}.Infinite ∧
      {m | coords ℚ (z m) ∈ T}.Infinite := by
  obtain ⟨b,hT,hb⟩ := subsequence f le hr hX he hi hh hp hm hs hz
  refine ⟨b,_,extension hT,index f hs.le b,?_,?_⟩
  · exact hb.mono fun n h => ⟨h,Set.mem_image_of_mem _ h.2.1⟩
  · have hm' : Function.Injective (fun n : ℕ => 2*h*n) :=
      fun _ _ he => Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2*h) he
    apply (hb.image hm'.injOn).mono
    rintro _ ⟨n,hn,rfl⟩
    exact Set.mem_image_of_mem _ hn.2.1

theorem threshold [IsGalois ℚ K] (s : K →ₐ[ℚ] ℂ) (hX : 1 < X)
    (he : s x = X) (hm : IsLeast {n | Exceptional s x n} h)
    (hr : r = conjugateRank s (x^h)) (le : r ≤ k) (hz : BoundedRounding (consecutive X k) z) :
    ∃ (f : Frame (consecutive X r) K) (b : Fin r → K) (T : Set (Fin k → ℚ)),
      f.incl = s ∧ f.s = r ∧ GeometricThin ℚ T ∧ degree 2 (translated f b) ∧
      {n | Occurs f h le x b z n ∧ coords ℚ (z (2*h*n)) ∈ T}.Infinite ∧
      {m | coords ℚ (z m) ∈ T}.Infinite := by
  have hx : x ≠ 0 := by
    rintro rfl
    rw [map_zero] at he
    have : (0 : ℝ) = X := by exact_mod_cast he
    linarith
  obtain ⟨hp,hi,hd⟩ := (exceptional_iff s hx h).mp hm.1
  have hc := Nat.pos_of_dvd_of_pos hd hp
  have hh : h = Rank.collapse s x := hm.unique (least_exceptional s hx hi hc)
  have hrank (j : ℕ) (hj : 0 < j) :
      ∃ f : Frame (consecutive X j) K, f.incl = s ∧ 2*h ∣ f.M ∧ f.s = r := by
    obtain ⟨f,hf,_,hM⟩ := Frame.exists_with_lift s (consecutive X j)
      (fun i => x ^ (i.val+1)) (by simp [consecutive,he]) (fun _ => pow_ne_zero _ hx)
      (Nat.mul_pos (by decide : 0 < 2) hp)
    subst s
    refine ⟨f,rfl,hM,?_⟩
    rw [hr,hh]
    exact f.rank_link hX hj he hi hc (dvd_trans hd (dvd_trans (dvd_mul_left _ _) hM))
  obtain ⟨g,_,_,hg⟩ := hrank 1 (by decide)
  have hpos : 0 < r := hg ▸ g.rank_pos (by decide) (fun i => one_lt_pow₀ hX (Nat.succ_ne_zero _))
  obtain ⟨f,hf,hM,hf'⟩ := hrank r hpos
  rw [← hf] at he hh
  obtain ⟨b,T,hT,H⟩ := actual f le hpos hX he hi hh hp hM hf' hz
  exact ⟨f,b,T,hf,hf',hT,H⟩

end RPH.Boundary

