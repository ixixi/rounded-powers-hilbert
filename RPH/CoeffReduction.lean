module

public import RPH.CoeffClass
public import RPH.CoeffPeriods

@[expose] public section


/-! Exact local and global criteria in terms of the positive-degree coefficient array. -/
noncomputable section
open scoped Classical
open Finset Module Polynomial
namespace RPH.Coeff
variable {k J c h d : ℕ} {X : ℝ} {A : Fin J → Fin k → ℝ}
  {K : Type} [Field K] [NumberField K]

namespace Data
variable (D : Data X A K)

theorem sufficient (HM : Mixed) (HF : Fixed) (ha : independent A)
    (hi : IsIntegral ℤ D.x) (hh : h = Rank.collapse D.f.incl D.x) (hp : 0 < h)
    (hd : finrank ℚ (space X A h c) < conjugateRank D.f.incl (D.x^h)) :
    D.frame.GoodAt c := by
  let := D.f.galois
  intro d π ho hr hk N hN
  have hs := D.rank_eq hi hh hp
  rw [← hs,← D.dimension hi hh hp c ho hk] at hd
  obtain ⟨q,hq⟩ := D.multiple hh hp
  have hq' : 0 < q := Nat.pos_of_dvd_of_pos
    (show q ∣ D.f.M from hq ▸ dvd_mul_left _ _) D.f.pos
  let p := minpoly ℚ (D.x^h)
  have hp' : Irreducible p := minpoly.irreducible (Algebra.IsIntegral.isIntegral _)
  let : Fact ((p.map (algebraMap ℚ K)).Splits) := ⟨Normal.splits inferInstance _⟩
  let β : p.rootSet K := ⟨D.x^h, (mem_rootSet_of_ne hp'.ne_zero).mpr (minpoly.aeval _ _)⟩
  obtain ⟨w,hw,hw'⟩ := D.f.root_span (Nat.succ_pos J) D.base hq p hp' β rfl
  have hβ : 1 < ‖D.f.incl (D.x^h)‖ := by
    rw [map_pow,norm_pow]
    exact one_lt_pow₀ D.growth hp.ne'
  have hg := (least_exceptional _ D.nonzero hi (hh ▸ hp)).1.2.2
  rw [← hh] at hg
  have hall (i : p.rootSet K) : ∃ σ : K ≃ₐ[ℚ] K, σ (D.x^h) = i.val := by
    obtain ⟨σ,e,he,he'⟩ := Rank.send_root hp' β i
    exact ⟨σ,by rw [← he,he']⟩
  choose τ ht using hall
  have hl (i : p.rootSet K) (hneq : i ≠ β) : ‖D.f.incl i.val‖ ≤ 1 := by
    rw [← ht i]
    exact hg (τ i) (fun hi => hneq (Subtype.ext ((ht i).symm.trans hi)))
  have hinj (n : ℕ) (hn : 0 < n) : Function.Injective (fun γ : p.rootSet K => γ.val^n) :=
    Rank.powers_injective hp' D.f.incl.toRingHom β hβ hl hn
  rw [D.formula β.property hq w hw τ ht hinj hr hk]
  exact standard HM HF D.f.incl hβ (hi.pow h) hg hs w ⟨hw',D.f.value_relations hq' hw⟩
    τ ht (fun j => π (D.coefficient c j))
    (fun j _ _ he => D.conjugated_eq hh hp hr hk j he) (D.conjugated_full ha ho hr c) hd N hN

theorem residue (HM : Mixed) (HF : Fixed)
    (hm : IsLeast {n : ℕ | 0 < n ∧ (Main.Pisot (X^n) ∨ Main.Salem (X^n))} h)
    (c : ℕ) :
    D.frame.GoodAt c ↔ independent A ∧
      finrank ℚ (space X A h (c % h)) < Main.threshold_rank (X^h) := by
  obtain ⟨hi,hh,_,he⟩ := D.first hm
  rw [space_mod D.large,he]
  exact ⟨fun H => ⟨D.needs_independence c H,D.necessary_dimension hi hh hm.1.1 c H⟩,
    fun H => D.sufficient HM HF H.1 hi hh hm.1.1 H.2⟩

theorem criterion (HM : Mixed) (HF : Fixed) :
    D.frame.Good ↔ good X A := by
  constructor
  · intro H
    refine ⟨D.needs_independence 0 (H 0 D.frame.pos),?_⟩
    intro h hm c hc
    have hd := (D.first hm).2.2.1
    have ht := H c (hc.trans_le (Nat.le_of_dvd D.frame.pos hd))
    have hr := ((D.residue HM HF hm c).mp ht).2
    rwa [Nat.mod_eq_of_lt hc] at hr
  · intro H c _
    by_cases he : ∃ n, Exceptional D.f.incl D.x n
    · obtain ⟨n,hn⟩ := he
      obtain ⟨hn',hi,hd⟩ := (exceptional_iff _ D.nonzero n).mp hn
      have hp := Nat.pos_of_dvd_of_pos hd hn'
      have hm := least_exceptional _ D.nonzero hi hp
      rw [← D.exceptional_set] at hm
      exact (D.residue HM HF hm c).mpr ⟨H.1,H.2 _ hm _ (Nat.mod_lt _ hp)⟩
    · exact D.infinite_good he H.1 c

end Data

theorem reduction (HM : Mixed) (HF : Fixed) (hX : 1 < X) (ha : IsAlgebraic ℚ X)
    (hA : ∀ j i, IsAlgebraic ℚ (A j i)) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (f : LocalFrame (center X A) L),
      (f.Good ↔ good X A) ∧
      ∀ h, IsLeast {n : ℕ | 0 < n ∧ (Main.Pisot (X^n) ∨ Main.Salem (X^n))} h →
        h ∣ f.M ∧ ∀ c < f.M, f.GoodAt c ↔ independent A ∧
          finrank ℚ (space X A h (c % h)) < Main.threshold_rank (X^h) := by
  obtain ⟨L,_,_,⟨D⟩⟩ := exists_data hX ha hA
  exact ⟨L,inferInstance,inferInstance,D.frame,D.criterion HM HF,fun h hm =>
    ⟨(D.first hm).2.2.1,fun c _ => D.residue HM HF hm c⟩⟩

end RPH.Coeff
