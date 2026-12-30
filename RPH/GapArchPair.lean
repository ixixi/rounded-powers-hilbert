module

public import RPH.GapRadius

@[expose] public section


/-! Maximal weights at each archimedean place. -/
noncomputable section
open NumberField Finset RPH.Edge Polynomial
open scoped Classical
namespace RPH.SimplePrime.Gap
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {s : K →ₐ[ℚ] ℂ} {x : K} {β : ℝ}

theorem arch_pair (he : s x = β) (ht : Main.Pisot β ∨ Main.Salem β)
    (hr : 2 < Main.threshold_rank β) (v : InfinitePlace K) :
    ∃ i j : Roots x, i ≠ j ∧ i.val * j.val ≠ 1 ∧ v.val i.val = β ∧
      v.val j.val = rho s x ∧ ∀ u : Roots x, u ≠ i → v.val u.val ≤ rho s x := by
  have hβ := base_gt ht
  obtain ⟨τ,hτ⟩ := ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := ℚ)
    s.toRingHom (InfinitePlace.embedding v) (Subsingleton.elim _ _)
  let σ := τ.symm
  let p := minpoly ℚ x
  let : Fact ((p.map (algebraMap ℚ K)).Splits) := ⟨Normal.splits inferInstance _⟩
  let e : Equiv.Perm (Roots x) := Gal.galActionHom p K (Gal.restrict p K σ)
  have hv (u : Roots x) : v.val u.val = ‖s (e u).val‖ := by
    have ee : (e u).val = σ u.val := Gal.galActionHom_restrict p K σ u
    change v u.val = _
    rw [ee,← InfinitePlace.norm_embedding_eq,← hτ]
    rfl
  obtain ⟨k,hk,hk'⟩ := rho_eq s (lt_trans (by decide : 1 < 2) (degree_gt he hr))
  let i := e.symm (principal x)
  let j := e.symm k
  have hi : v.val i.val = β := by
    rw [hv,show e i = principal x from e.apply_symm_apply _]
    change ‖s x‖ = _
    rw [he,Complex.norm_real,Real.norm_of_nonneg (by linarith)]
  have hj : v.val j.val = rho s x := by
    rw [hv,show e j = k from e.apply_symm_apply _]
    exact hk'.symm
  refine ⟨i,j,?_,?_,hi,hj,?_⟩
  · exact fun h => hk (congrArg Subtype.val (e.symm.injective h.symm))
  · intro h
    have hm := pair_log_pos he ht hr
    have hm' : β * rho s x = 1 := by rw [← hi,← hj,← map_mul,h,map_one]
    rw [hm',Real.log_one] at hm
    exact lt_irrefl _ hm
  intro u hu
  rw [hv]
  exact le_rho _ _ (fun h => hu (e.injective ((Subtype.ext h : e u = principal x).trans
    (e.apply_symm_apply _).symm)))

theorem salem_finite (he : s x = β) (hs : Main.Salem β)
    (v : FinitePlace K) (i : Roots x) : v.val i.val = 1 := by
  let : Fact (((minpoly ℚ x).map (algebraMap ℚ K)).Splits) := ⟨Normal.splits inferInstance _⟩
  obtain ⟨σ,hσ⟩ := ((Main.types he hs.1).2.mp hs).2.2
  let γ : Roots x := ⟨σ x,rootSet_mapsTo σ.toAlgHom (principal x).property⟩
  let j : Roots x := ⟨i.val⁻¹,Rank.reciprocal_roots (minpoly.irreducible
    (Algebra.IsIntegral.isIntegral x)) s γ hσ i⟩
  have h := lifted_int he (.inr hs)
  have hv : v.val i.val⁻¹ ≤ 1 := finite_integral_le (root_int h j) v
  rw [map_inv₀,inv_le_one₀ (v.val.pos (root_ne (lifted_ne he (.inr hs)) i))] at hv
  exact le_antisymm (finite_integral_le (root_int h i) v) hv

theorem pair_arch_le (he : s x = β) (ht : Main.Pisot β ∨ Main.Salem β)
    (hr : 2 < Main.threshold_rank β) (v : InfinitePlace K)
    (i j : Roots x) (hij : i ≠ j) :
    Real.log (v.val i.val) + Real.log (v.val j.val) ≤ Real.log (β * rho s x) := by
  obtain ⟨a,_,_,_,ha,_,h⟩ := arch_pair he ht hr v
  have hb : 0 < β := zero_lt_one.trans (base_gt ht)
  have hρ : rho s x ≤ β := (rho_le he ht hr).trans (base_gt ht).le
  have hv (j : Roots x) : 0 < v.val j.val := v.val.pos (root_ne (lifted_ne he ht) j)
  rw [Real.log_mul hb.ne' (rho_pos he ht hr).ne']
  by_cases hi : i = a
  · rw [hi,ha]
    exact add_le_add_right (Real.log_le_log (hv _) (h j (fun e => hij (hi.trans e.symm)))) _
  by_cases hj : j = a
  · rw [hj,ha,add_comm]
    exact add_le_add_right (Real.log_le_log (hv _) (h i hi)) _
  exact add_le_add (Real.log_le_log (hv i) ((h i hi).trans hρ))
    (Real.log_le_log (hv j) (h j hj))

theorem single_arch_le (he : s x = β) (ht : Main.Pisot β ∨ Main.Salem β)
    (hr : 2 < Main.threshold_rank β) (v : InfinitePlace K) (i : Roots x) :
    Real.log (v.val i.val) ≤ Real.log β := by
  obtain ⟨a,_,_,_,ha,_,h⟩ := arch_pair he ht hr v
  apply Real.log_le_log (v.val.pos (root_ne (lifted_ne he ht) i))
  by_cases hi : i = a
  · exact (hi ▸ ha).le
  exact (h i hi).trans ((rho_le he ht hr).trans (base_gt ht).le)

end RPH.SimplePrime.Gap
