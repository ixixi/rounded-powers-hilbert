module

public import RPH.SimplePrimeFull

@[expose] public section


/-! A full difference space with at least one coordinate forces a
nontrivial torus. The empty tuple only evaluates constants. -/

noncomputable section
open Filter RPH.VojtaUse
namespace RPH.SimplePrime
variable {k c : ℕ} {a : ℕ → Fin k → ℝ} {K : Type} [Field K] [NumberField K]
  {z : ℕ → Fin k → ℤ} (f : LocalFrame a K)

theorem rank_of_full (hk : 0 < k) (hw : f.W c = ⊤) : 0 < f.s := by
  by_contra! hs
  have hz : ∀ u : Fin f.s → ℤ, u = 0 := by
    intro u
    funext i
    have hi := i.isLt
    omega
  have hzero {x : K} {v : RPH.Place K} (h : grows f.incl v x) : f.coeff c v x = 0 := by
    by_contra hn
    obtain ⟨u,_,hu⟩ := f.support_of_chart hn
    have he : x = 1 := by rw [← hu,hz u]; simp [LocalFrame.value]
    rw [he] at h
    cases v <;> simp [grows] at h
  have hb : f.W c ≤ ⊥ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,v,w,hv,hw',rfl⟩
    simp [hzero hv,hzero hw']
  rw [hw] at hb
  have : (fun _ : Fin k => (1:K)) = 0 :=
    (Submodule.mem_bot K).mp (hb (Submodule.mem_top))
  exact one_ne_zero (congrFun this ⟨0,hk⟩)

theorem full_space (setup : OAI.NumberTheory.Vojta.Setup)
    (theoremA : Truncated) (hreg : LogForm.RegularFactorial)
    (hw : ∀ c < f.M, f.W c = ⊤) (hz : Sublinear id (fun m => logErrorAt a m (z m)))
    (G : MvPolynomial (Fin k) ℤ) (hG : Squarefree (MvPolynomial.map (algebraMap ℤ K) G)) :
    let b n := MvPolynomial.eval (z n) G
    (∀ᶠ n in atTop, b n ≠ 0) ∧
    Sublinear id (fun n => logR1 (b n) - Real.log |(b n:ℝ)|) ∧
    Sublinear id (fun n => logsf (b n) - Real.log |(b n:ℝ)|) ∧
    Sublinear id (fun n => lograd (b n) - Real.log |(b n:ℝ)|) := by
  by_cases hk : 0 < k
  · exact fixed_full f setup theoremA hreg (rank_of_full f hk (hw 0 f.pos)) hw hz G hG
  have he : k = 0 := by omega
  subst k
  obtain ⟨r,hr⟩ := (MvPolynomial.isEmptyRingEquiv ℤ (Fin 0)).symm.surjective G
  rw [MvPolynomial.isEmptyRingEquiv_symm_apply] at hr
  subst G
  have hn : r ≠ 0 := by
    intro h
    exact hG.ne_zero (by rw [h,map_zero,map_zero])
  simp only [MvPolynomial.eval_C]
  exact ⟨Eventually.of_forall (fun _ => hn),sublinear_const strictMono_id _,
    sublinear_const strictMono_id _,sublinear_const strictMono_id _⟩

end RPH.SimplePrime
