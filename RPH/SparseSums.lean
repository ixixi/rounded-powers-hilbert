module

public import RPH.SparseLattice
public import RPH.CharacterChange

@[expose] public section


/-! Exact coefficients and exponents of the quotient map after every power pullback. -/
noncomputable section
open scoped Classical
open Finset Polynomial
namespace RPH.Sparse
open Survivors
variable {k d h c M q : ℕ} {K : Type} [Field K] [NumberField K] {D : Fin k → ℕ}
variable {a : Fin k → ℝ} (f : Frame a K)

def powerSum {ι : Type} [Fintype ι] {s : ℕ} (v : ι → Fin s → ℤ)
    (E : Fin d → ℕ) (A : Fin d → ι → ℂ) (j : Fin d) : Functions s ℂ :=
  ∑ i, algebraMap ℂ (Functions s ℂ) (A j i) * character 1 (v i) ^ E j

theorem row_formula {x : K} (hx : 1 < ‖f.incl x‖)
    (hD : ∀ i, 0 < D i) (hb : ∀ i, f.b i = x ^ D i) (hm : f.M = h*q)
    (e : Fin d → Fin k) (hker : LinearMap.ker (selectRows e) = f.W c)
    (j : Fin d) (hc : h ∣ D (e j) * c) {p : ℚ[X]}
    (hβ : x^h ∈ p.rootSet K) (w : p.rootSet K → Fin f.s → ℤ)
    (hw : ∀ i, f.value (w i) = i.val ^ (q * univ.gcd D))
    (hall : ∀ γ : p.rootSet K, ∃ σ : K ≃ₐ[ℚ] K, γ.val = σ (x^h))
    (hinj : ∀ n : ℕ, 0 < n → Function.Injective (fun γ : p.rootSet K => γ.val^n))
    (N : ℕ) :
    f.pullback (selectRows e) c N j =
      ∑ i : p.rootSet K, algebraMap ℂ (Functions f.s ℂ) (f.incl (i.val ^ (D (e j) * c / h))) *
        character 1 (w i) ^ (N * (D (e j) / univ.gcd D)) := by
  let u := D (e j) / univ.gcd D
  let V : p.rootSet K → Fin f.s → ℤ := fun γ => u • w γ
  have hV (γ : p.rootSet K) (σ : K ≃ₐ[ℚ] K) (hσ : γ.val = σ (x^h)) :
      f.value (V γ) = σ (f.b (e j) ^ f.M) := char_value f hσ hb hm (hw γ) (e j)
  have hq : 0 < q := Nat.pos_of_dvd_of_pos (show q ∣ f.M from hm ▸ dvd_mul_left _ _) f.pos
  have hv : Function.Injective V := by
    intro γ δ heq
    have heq' := congrArg f.value heq
    simp only [V,u, f.value_pow, hw, ← pow_mul,mul_assoc,
      Nat.mul_div_cancel' (show univ.gcd D ∣ D (e j) from gcd_dvd (mem_univ _))] at heq'
    exact hinj _ (Nat.mul_pos hq (hD (e j))) heq'
  have hsub : univ.image V ⊆ f.support := by
    intro v hv
    obtain ⟨γ,_,rfl⟩ := mem_image.mp hv
    obtain ⟨σ,hσ⟩ := hall γ
    obtain ⟨v,hv,heq⟩ := f.covers σ (e j)
    rwa [show V γ = v from f.value_injective ((hV γ σ hσ).trans heq.symm)]
  have hzero (v : Fin f.s → ℤ) (hv : v ∉ univ.image V) :
      f.projected (selectRows e) c v j = 0 := by
    rw [Frame.projected]
    split
    · rename_i hg
      cases hg.choose with
      | inr => rfl
      | inl σ =>
        change (if σ (f.value v) = f.b (e j) ^ f.M then σ.symm (f.b (e j) ^ c) else 0) = 0
        apply ite_eq_right
        intro h'
        let γ : p.rootSet K := ⟨σ.symm (x^h),rootSet_mapsTo σ.symm.toAlgHom hβ⟩
        apply hv
        refine mem_image.mpr ⟨γ,mem_univ _,f.value_injective ?_⟩
        rw [hV γ σ.symm rfl,← h',σ.symm_apply_apply]
    · rfl
  rw [Frame.pullback,← sum_subset hsub, sum_image hv.injOn]
  · refine sum_congr rfl (fun γ _ => ?_)
    obtain ⟨σ,hσ⟩ := hall γ
    have hg : grows f.incl (.inl σ.symm) (f.value (V γ)) := by
      rw [grows,hV γ σ hσ,σ.symm_apply_apply,hb,map_pow,map_pow,norm_pow,norm_pow]
      exact one_lt_pow₀ (one_lt_pow₀ hx (hD _).ne') f.pos.ne'
    have hproj : f.projected (selectRows e) c (V γ) j = γ.val ^ (D (e j) * c / h) := by
      rw [f.projected_eq _ _ hker _ hg,hV γ σ hσ]
      change (if σ.symm (σ (f.b (e j) ^ f.M)) = f.b (e j) ^ f.M then
        σ (f.b (e j) ^ c) else 0) = _
      rw [σ.symm_apply_apply,ite_eq_left rfl,hb,hσ,← map_pow,← pow_mul,← pow_mul,
        Nat.mul_div_cancel' hc]
    rw [hproj]
    congr 1
    change character N (u • w γ) = character 1 (w γ) ^ (N * u)
    rw [character_nsmul, CharacterChange.power, pow_mul]
  · intro v _ hv
    rw [hzero v hv,map_zero,map_zero,zero_mul]

theorem survivors {x : K} (hx : 1 < ‖f.incl x‖) (hi : IsIntegral ℤ x)
    (hk : 0 < k) (hD : ∀ i, 0 < D i) (hI : Function.Injective D)
    (hb : ∀ i, f.b i = x ^ D i) (hh : h = Rank.collapse f.incl x)
    (hM : h ∣ f.M) (c : ℕ) :
    let p := minpoly ℚ (x^h)
    let e := indices D h c
    f.s = conjugateRank f.incl (x^h) ∧
    LinearMap.ker (selectRows e) = f.W c ∧
    ∃ w : p.rootSet K → Fin f.s → ℤ,
      Lattice (fun γ => γ.val) w ∧
      ∀ N, f.pullback (selectRows e) c N =
        powerSum w (fun j => N * (D (e j) / univ.gcd D))
          (fun j γ => f.incl (γ.val ^ (D (e j) * c / h))) := by
  let := f.galois
  have hp : 0 < h := Nat.pos_of_dvd_of_pos hM f.pos
  have hn : x ≠ 0 := by intro h₀; simp [h₀] at hx; linarith
  have hker : LinearMap.ker (selectRows (indices D h c)) = f.W c := by
    rw [Frame.W,funext hb]
    exact indices_ker _ hx hi f.pos hh hM hD hI c
  obtain ⟨q,hq⟩ := hM
  have hq' : 0 < q := Nat.pos_of_dvd_of_pos (show q ∣ f.M from hq ▸ dvd_mul_left _ _) f.pos
  have hd : 0 < univ.gcd D := Nat.pos_of_dvd_of_pos (gcd_dvd (mem_univ _)) (hD ⟨0,hk⟩)
  let p := minpoly ℚ (x^h)
  have hp' : Irreducible p := minpoly.irreducible (Algebra.IsIntegral.isIntegral _)
  let : Fact ((p.map (algebraMap ℚ K)).Splits) := ⟨Normal.splits inferInstance _⟩
  let β : p.rootSet K := ⟨x^h, (mem_rootSet_of_ne hp'.ne_zero).mpr (minpoly.aeval _ _)⟩
  obtain ⟨w,hw,hs⟩ := lattice f hn hk hD hb hq p hp' β rfl
  have hβ : 1 < ‖f.incl β.val‖ := by
    change 1 < ‖f.incl (x^h)‖
    rw [map_pow,norm_pow]
    exact one_lt_pow₀ hx hp.ne'
  have hg := (least_exceptional f.incl (x := x)
    (by intro h0; simp [h0] at hx; linarith) hi (hh ▸ hp)).1.2.2
  rw [← hh] at hg
  have hall (i : p.rootSet K) : ∃ σ : K ≃ₐ[ℚ] K, i.val = σ (x^h) := by
    obtain ⟨σ,e,he',he''⟩ := Rank.send_root hp' β i
    exact ⟨σ,by rw [← he',he'']⟩
  have hl (i : p.rootSet K) (hneq : i ≠ β) : ‖f.incl i.val‖ ≤ 1 := by
    obtain ⟨σ,hσ⟩ := hall i
    rw [hσ]
    exact hg σ (fun hi => hneq (Subtype.ext (hσ.trans hi)))
  have hinj (n : ℕ) (hn : 0 < n) : Function.Injective (fun γ : p.rootSet K => γ.val^n) :=
    Rank.powers_injective hp' f.incl.toRingHom β hβ hl hn
  refine ⟨rank f hx hi hp hg (Nat.mul_pos hq' hd) hw hs.1,hker,w,hs,?_⟩
  intro N
  funext j
  exact row_formula f hx hD hb hq _ hker j (indices_dvd D h c j) β.property w hw hall hinj N

theorem exponents {d N : ℕ} (hD : ∀ i, 0 < D i) (hi : Function.Injective D)
    (e : Fin d → Fin k) (he : Function.Injective e) (hN : 0 < N) :
    (∀ j, 0 < N * (D (e j) / univ.gcd D)) ∧
      Function.Injective (fun j => N * (D (e j) / univ.gcd D)) := by
  have H (j) : univ.gcd D ∣ D (e j) := gcd_dvd (mem_univ _)
  constructor
  · intro j
    exact Nat.mul_pos hN (Nat.div_pos (Nat.le_of_dvd (hD _) (H j))
      (Nat.pos_of_dvd_of_pos (H j) (hD _)))
  · intro i j hij
    have H' := congrArg (fun n => univ.gcd D * n) (Nat.mul_left_cancel hN hij)
    exact he (hi (by simpa only [Nat.mul_div_cancel' (H i),Nat.mul_div_cancel' (H j)] using H'))

end RPH.Sparse
