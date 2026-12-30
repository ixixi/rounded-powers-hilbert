module

public import RPH.SeriesSpec

@[expose] public section


/-! A root in a ring of germs may land on several factors at different
indices. Select a factor with nonunit evaluation and then pass to a
subsequence on which this one factor vanishes. -/
noncomputable section
open Filter Polynomial RPH.Parameters RPH.GenericGerms
open scoped Classical
namespace RPH.Series
variable {L K : Type} [Field K] [Field L]

theorem nonunit_factor (φ : L[X] →+* Sequences K) {F : L[X]} (hf : F ≠ 0)
    (h : ¬ IsUnit (φ F)) : ∃ Q : L[X], Q ∣ F ∧ Irreducible Q ∧ ¬ IsUnit (φ Q) := by
  induction F using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (hf rfl).elim
  | unit u hu => exact (h (hu.map φ)).elim
  | mul a i _ hi ih =>
    rw [_root_.map_mul] at h
    by_cases hh : IsUnit (φ i)
    · obtain ⟨q,hq,hq',hne⟩ := ih (right_ne_zero_of_mul hf) (fun hu => h (hh.mul hu))
      exact ⟨q,hq.trans (dvd_mul_left _ _),hq',hne⟩
    exact ⟨i,dvd_mul_right _ _,hi,hh⟩

theorem restrict_zero {x : Sequences K} (hx : ¬ IsUnit x) :
    ∃ r : ℕ → ℕ, ∃ hr : StrictMono r, restrict K hr x = 0 := by
  induction x using Germ.inductionOn with
  | h y =>
    have h : ∃ᶠ n in atTop, y n = 0 := fun hn => hx (unit_of_nonzero hn)
    obtain ⟨r,hr,he⟩ := extraction_of_frequently_atTop h
    exact ⟨r,hr,Germ.coe_eq.mpr (Eventually.of_forall he)⟩

theorem lifted_factor (φ : L →+* Sequences K) {F : L[X]} (hf : F ≠ 0)
    {y : Sequences K} (hy : F.eval₂ φ y = 0) :
    ∃ Q : L[X], Q ∣ F ∧ Irreducible Q ∧
    ∃ r : ℕ → ℕ, ∃ hr : StrictMono r, ∃ τ : AdjoinRoot Q →+* Sequences K,
      τ.comp (AdjoinRoot.of Q) = (restrict K hr).comp φ ∧ τ (AdjoinRoot.root Q) = restrict K hr y := by
  obtain ⟨Q,hQ,hi,hn⟩ := nonunit_factor (eval₂RingHom φ y) hf (fun h => h.ne_zero hy)
  obtain ⟨r,hr,he⟩ := restrict_zero hn
  change restrict K hr (Q.eval₂ φ y) = 0 at he
  rw [hom_eval₂] at he
  exact ⟨Q,hQ,hi,r,hr,AdjoinRoot.lift _ _ he,AdjoinRoot.lift_comp_of he,AdjoinRoot.lift_root he⟩

end RPH.Series
