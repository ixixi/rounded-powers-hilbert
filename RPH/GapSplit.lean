module

public import RPH.CoeffDegree
public import RPH.GapProjection

@[expose] public section


/-! Off the multiples of the exceptional exponent, the free coordinates
are either both coordinates or the first one alone. -/
noncomputable section
open RPH.Projection RPH.Survivors RPH.Edge
open scoped Classical
namespace RPH.SimplePrime.Gap
variable {K : Type} [Field K] [NumberField K] {X : ℝ} {x : K} {h c : ℕ}

theorem step_two (hh : 0 < h) (hc : ¬ h ∣ c) (hd : h ∣ 2*c) :
    2 = h / h.gcd c := by
  have he := (Rank.survives hh 2 c).mp hd
  have hn : ¬ h / h.gcd c ∣ 1 := by simpa only [← Rank.survives hh,one_mul] using hc
  have hp := Rank.step_pos hh c
  have hl := Nat.le_of_dvd (by decide : 0 < 2) he
  by_contra hne
  have hu : h / h.gcd c = 1 := by omega
  exact hn (dvd_of_eq hu)

def halfSplit {W : Submodule K (Fin 2 → K)}
    (hw : LinearMap.ker (pick 2 (by decide : 0 < 2)) = W) : Split W 1 1 where
  π := pick 2 (by decide : 0 < 2)
  pick := fun _ => 0
  injections := fun _ _ _ => Subsingleton.elim _ _
  kernel := hw
  onto := pick_surj 2 (by decide : 0 < 2)
  rational := by
    intro i j
    fin_cases j
    change ∃ q : ℚ, (Pi.single i 1 : Fin 2 → K) 1 = algebraMap ℚ K q
    by_cases h : (1 : Fin 2) = i
    · exact ⟨1,by simp [h]⟩
    · exact ⟨0,by simp [h]⟩
  pair := by
    constructor
    · intro a b h
      have h₀ : a 0 = b 0 := congrFun (congrArg Prod.snd h) 0
      have h₁ : a 1 = b 1 := congrFun (congrArg Prod.fst h) 0
      funext i
      fin_cases i
      · exact h₀
      · exact h₁
    rintro ⟨y,z⟩
    refine ⟨![z 0,y 0], Prod.ext ?_ ?_⟩ <;> funext i <;> fin_cases i <;> rfl
  restrict := by
    constructor
    · intro a b h
      have h₀ : a.val 0 = b.val 0 := congrFun h 0
      have ha : a.val 1 = 0 :=
        congrFun (LinearMap.mem_ker.mp (show a.val ∈
          LinearMap.ker (pick (K := K) 2 (by decide : 0 < 2)) by rw [hw]; exact a.property)) 0
      have hb : b.val 1 = 0 :=
        congrFun (LinearMap.mem_ker.mp (show b.val ∈
          LinearMap.ker (pick (K := K) 2 (by decide : 0 < 2)) by rw [hw]; exact b.property)) 0
      apply Subtype.ext
      funext i
      fin_cases i
      · exact h₀
      · exact ha.trans hb.symm
    intro y
    have hy : ![y 0,(0 : K)] ∈ W := by
      rw [← hw,LinearMap.mem_ker]
      funext i
      fin_cases i
      rfl
    refine ⟨⟨_,hy⟩,?_⟩
    funext i
    fin_cases i
    rfl

variable (f : Frame (consecutive X 2) K) (he : f.incl x = (X : ℂ))
  (hx : 1 < X) (hm : Coeff.First X h) (hd : h ∣ f.M)

include he hm in
theorem first_integral : IsIntegral ℤ x :=
  IsIntegral.of_pow hm.1.1 ((lift_integral (lift_pow he h)).mpr
    (hm.1.2.elim (·.2.1) (·.2.1)))

include he hx hm hd in
theorem full_off (hc : ¬ h ∣ 2*c) : f.localFrame.W c = ⊤ := by
  let _ := f.galois
  have hh := Coeff.first_collapse he hx hm
  apply top_unique
  intro z _
  rw [f.localFrame_W,Frame.W,f.bases x he,Rank.differences_iff _
    (lift_norm he hx) (first_integral f he hm) f.pos (hh ▸ hd),← hh]
  intro i hi
  exfalso
  apply hc
  fin_cases i
  · exact dvd_mul_of_dvd_right (by simpa using hi) _
  · exact hi

include he hx hm hd in
theorem half_off (hc : ¬ h ∣ c) (hs : h ∣ 2*c) :
    ∃ P : Split (f.localFrame.W c) 1 1, P.π = pick 2 (by decide : 0 < 2) ∧ P.pick 0 = 0 := by
  let _ := f.galois
  have hk := pick_kernel f (lift_norm he hx) he (first_integral f he hm)
    (Coeff.first_collapse he hx hm) hd (by decide : 0 < 2) (step_two hm.1.1 hc hs)
  rw [← f.localFrame_W] at hk
  exact ⟨halfSplit hk,rfl,rfl⟩

end RPH.SimplePrime.Gap
