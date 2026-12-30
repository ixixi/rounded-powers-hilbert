module

public import RPH.RobustConjugates

@[expose] public section


/-! At any passing residue the original, unmodified projection has full
logarithmic rank at every field-valued point with at most one relation. -/
noncomputable section
open scoped Classical
open Finset Polynomial
namespace RPH.Coeff.Data
open SimplePrime Projection
variable {k J p l h : ℕ} {X : ℝ} {A : Fin J → Fin k → ℝ}
  {K : Type} [Field K] [NumberField K] (D : Data X A K)

theorem robust_finite (c : ℕ) (hc : D.frame.GoodAt c) (P : Split (D.frame.W c) p l)
    (hi : IsIntegral ℤ D.x) (hh : h = Rank.collapse D.f.incl D.x) (hp : 0 < h) :
    RowsRobust D.frame P := by
  let := D.f.galois
  have ha := D.needs_independence c hc
  have hd := D.necessary_dimension hi hh hp c hc
  have hs := D.rank_eq hi hh hp
  rw [← hs,← D.dimension hi hh hp c P.onto P.kernel] at hd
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
  have he := D.formula β.property hq w hw τ ht hinj P.rational P.kernel 1
  rw [RowsRobust,row_identity _ _ _ _ he]
  exact robust_standard D.f.incl hβ (hi.pow h) hg hs w ⟨hw',D.f.value_relations hq' hw⟩
    τ ht (fun j => P.π (D.coefficient c j)) (fun j _ _ eq =>
      D.conjugated_eq hh hp P.rational P.kernel j eq)
    (D.conjugated_full ha P.onto P.rational c) hd 1 Nat.one_pos

theorem robust (c : ℕ) (hc : D.frame.GoodAt c) (P : Split (D.frame.W c) p l) :
    RowsRobust D.frame P := by
  let := D.f.galois
  by_cases he : ∃ n, Exceptional D.f.incl D.x n
  · obtain ⟨n,hn⟩ := he
    obtain ⟨hn',hi,hd⟩ := (exceptional_iff _ D.nonzero n).mp hn
    exact D.robust_finite c hc P hi rfl (Nat.pos_of_dvd_of_pos hd hn')
  · have hzero : P.π = 0 := LinearMap.ker_eq_top.mp
      (P.kernel.trans (D.infinite he (D.needs_independence c hc) c))
    intro E _ _ φ hy L hL i
    obtain ⟨x,hx⟩ := P.onto (fun _ => 1)
    rw [hzero] at hx
    exact (zero_ne_one (congrFun hx i : (0 : K) = 1)).elim

end RPH.Coeff.Data
