module

public import RPH.GapDelta

@[expose] public section


/-! Radius of the non-principal conjugates and positivity after correction. -/
noncomputable section
open NumberField Finset RPH.Edge
open scoped Classical
namespace RPH.SimplePrime.Gap
variable {K : Type} [Field K] [NumberField K] {s : K →ₐ[ℚ] ℂ} {x : K} {β : ℝ}

def rho (s : K →ₐ[ℚ] ℂ) (x : K) : ℝ :=
  let T := univ.filter (fun i : Roots x => i.val ≠ x)
  if h : T.Nonempty then T.sup' h (fun i => ‖s i.val‖) else 0

def slope (s : K →ₐ[ℚ] ℂ) (x : K) (β : ℝ) (b₁ b₂ : ℤ) : ℝ :=
  if Main.Salem β ∨ b₁ ≠ 0 then Real.log β
  else Real.log (β * rho s x) - (if b₂ = 0 then delta x else 0)

theorem le_rho (s : K →ₐ[ℚ] ℂ) (i : Roots x) (h : i.val ≠ x) :
    ‖s i.val‖ ≤ rho s x := by
  let T := univ.filter (fun i : Roots x => i.val ≠ x)
  have hm : i ∈ T := mem_filter.mpr ⟨mem_univ _,h⟩
  rw [rho,dite_eq_left (show T.Nonempty from ⟨_,hm⟩)]
  exact le_sup' (fun t : Roots x => ‖s t.val‖) hm

theorem rho_eq (s : K →ₐ[ℚ] ℂ) (hd : 1 < Fintype.card (Roots x)) :
    ∃ i : Roots x, i.val ≠ x ∧ rho s x = ‖s i.val‖ := by
  obtain ⟨i,j,h⟩ := Fintype.one_lt_card_iff.mp hd
  let T := univ.filter (fun i : Roots x => i.val ≠ x)
  have ht : T.Nonempty := by
    by_cases hi : i.val = x
    · exact ⟨j,mem_filter.mpr ⟨mem_univ _,fun e => h (Subtype.ext (hi.trans e.symm))⟩⟩
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  obtain ⟨a,ha,e⟩ := exists_mem_eq_sup' ht (fun i => ‖s i.val‖)
  exact ⟨a,(mem_filter.mp ha).2,by rw [rho,dite_eq_left ht]; exact e⟩

theorem base_gt (ht : Main.Pisot β ∨ Main.Salem β) : 1 < β :=
  ht.elim (·.1) (·.1)

theorem lifted_int (he : s x = β) (ht : Main.Pisot β ∨ Main.Salem β) : IsIntegral ℤ x :=
  (lift_integral he).mpr (ht.elim (·.2.1) (·.2.1))

theorem lifted_ne (he : s x = β) (ht : Main.Pisot β ∨ Main.Salem β) : x ≠ 0 :=
  lift_nonzero (lift_norm he (base_gt ht))

variable [IsGalois ℚ K]

theorem degree_gt (he : s x = β) (hr : 2 < Main.threshold_rank β) :
    2 < Fintype.card (Roots x) := by
  rw [card_roots,lift_minpoly he]
  unfold Main.threshold_rank at hr
  dsimp only at hr
  split_ifs at hr <;> omega

theorem rho_pos (he : s x = β) (ht : Main.Pisot β ∨ Main.Salem β)
    (hr : 2 < Main.threshold_rank β) : 0 < rho s x := by
  obtain ⟨i,_,hi⟩ := rho_eq s (lt_trans (by decide : 1 < 2) (degree_gt he hr))
  rw [hi]
  exact norm_pos_iff.mpr ((map_ne_zero_iff s s.injective).mpr (root_ne (lifted_ne he ht) i))

theorem rho_le (he : s x = β) (ht : Main.Pisot β ∨ Main.Salem β)
    (hr : 2 < Main.threshold_rank β) : rho s x ≤ 1 := by
  obtain ⟨i,hi,e⟩ := rho_eq s (lt_trans (by decide : 1 < 2) (degree_gt he hr))
  rw [e]
  have hs : Edge.Small s x :=
    ht.elim (fun h => ((Main.types he h.1).1.mp h).2.1) (fun h => ((Main.types he h.1).2.mp h).2.1)
  exact root_bound hs i (fun h => hi (congrArg Subtype.val h))

theorem rho_lt (he : s x = β) (hp : Main.Pisot β)
    (hr : 2 < Main.threshold_rank β) : rho s x < 1 := by
  obtain ⟨i,hi,e⟩ := rho_eq s (lt_trans (by decide : 1 < 2) (degree_gt he hr))
  obtain ⟨σ,hσ⟩ := conjugate x i
  rw [e]
  exact hp.2.2 _ ((Main.all_roots he).mpr ⟨σ,congrArg s hσ.symm⟩)
    (fun h => hi (s.injective (h.trans he.symm)))

theorem rho_salem (he : s x = β) (hs : Main.Salem β)
    (hr : 2 < Main.threshold_rank β) : rho s x = 1 := by
  obtain ⟨σ,hσ⟩ := ((Main.types he hs.1).2.mp hs).2.2
  let i : Roots x := ⟨σ x,Polynomial.rootSet_mapsTo σ.toAlgHom (principal x).property⟩
  have hi : i.val ≠ x := fun h => (lift_norm he hs.1).ne (hσ.symm.trans (congrArg (fun y => ‖s y‖) h))
  exact le_antisymm (rho_le he (.inr hs) hr) (hσ.symm.trans_le (le_rho s i hi))

theorem norm_upper (he : s x = β) (ht : Main.Pisot β ∨ Main.Salem β)
    (hr : 2 < Main.threshold_rank β) :
    Real.log ‖s (∏ i : Roots x, i.val)‖ ≤
      Real.log β + ((Fintype.card (Roots x) : ℝ) - 1) * Real.log (rho s x) := by
  have hβ := base_gt ht
  let Y := fun i : Roots x => i.val
  let r := fun i : Roots x => Real.log ‖s (Y i)‖
  have hb : r (principal x) = Real.log β := by
    change Real.log ‖s x‖ = _
    rw [he,Complex.norm_real,Real.norm_of_nonneg (by linarith)]
  have h : (∑ i ∈ univ.erase (principal x), r i) ≤
      ∑ _i ∈ univ.erase (principal x), Real.log (rho s x) := by
    apply sum_le_sum
    intro i hi
    exact Real.log_le_log (norm_pos_iff.mpr ((map_ne_zero_iff s s.injective).mpr
      (root_ne (lifted_ne he ht) i))) (le_rho s i (fun e => (mem_erase.mp hi).1 (Subtype.ext e)))
  have hn : 1 ≤ Fintype.card (Roots x) := le_trans (by decide : 1 ≤ 2) (degree_gt he hr).le
  rw [sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ _),card_univ,Nat.cast_sub hn,Nat.cast_one] at h
  change Real.log ‖s.toRingHom (∏ i, Y i)‖ ≤ _
  rw [Rank.log_product _ (b:=Y) (root_ne (lifted_ne he ht))]
  change ∑ i, r i ≤ _
  rw [← add_sum_erase _ r (mem_univ (principal x)),hb]
  exact add_le_add_right h _

theorem corrected_bound (he : s x = β) (ht : Main.Pisot β ∨ Main.Salem β)
    (hr : 2 < Main.threshold_rank β) :
    let d : ℝ := Fintype.card (Roots x)
    0 < (d-2)/d * Real.log (β / rho s x) ∧
      (d-2)/d * Real.log (β / rho s x) ≤ Real.log (β * rho s x) - delta x := by
  intro d
  have hβ := base_gt ht
  have hb : 0 < β := lt_trans zero_lt_one hβ
  have hp := rho_pos he ht hr
  have hl := rho_le he ht hr
  have hd : 2 < d := by unfold d; exact_mod_cast degree_gt he hr
  have hd' : 0 < d := by linarith
  refine ⟨mul_pos (div_pos (by linarith) hd') (Real.log_pos ((one_lt_div hp).mpr (hl.trans_lt hβ))),?_⟩
  have H : d * delta x ≤ 2 * (Real.log β + (d-1)*Real.log (rho s x)) :=
    (delta_bound s (lifted_ne he ht) (lifted_int he ht)
      (lt_trans (by decide : 1 < 2) (degree_gt he hr))).trans
      (mul_le_mul_of_nonneg_left (norm_upper he ht hr) (by norm_num))
  rw [Real.log_div hb.ne' hp.ne',Real.log_mul hb.ne' hp.ne',div_mul_eq_mul_div]
  apply (div_le_iff₀ hd').mpr
  linarith

theorem corrected_pos (he : s x = β) (ht : Main.Pisot β ∨ Main.Salem β)
    (hr : 2 < Main.threshold_rank β) : 0 < Real.log (β * rho s x) - delta x :=
  (corrected_bound he ht hr).1.trans_le (corrected_bound he ht hr).2

theorem pair_log_pos (he : s x = β) (ht : Main.Pisot β ∨ Main.Salem β)
    (hr : 2 < Main.threshold_rank β) : 0 < Real.log (β * rho s x) := by
  have hn := delta_nonneg (lifted_ne he ht) (lifted_int he ht)
    (lt_trans (by decide : 1 < 2) (degree_gt he hr))
  linarith [corrected_pos he ht hr]

theorem slope_pos (he : s x = β) (ht : Main.Pisot β ∨ Main.Salem β)
    (hr : 2 < Main.threshold_rank β) (b₁ b₂ : ℤ) : 0 < slope s x β b₁ b₂ := by
  unfold slope
  split
  · exact Real.log_pos (base_gt ht)
  split
  · exact corrected_pos he ht hr
  rw [sub_zero]
  exact pair_log_pos he ht hr

end RPH.SimplePrime.Gap
