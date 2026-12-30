module

public import RPH.GroupComparison

@[expose] public section


/-! Restriction onto the earlier splitting group and the simultaneous
action on the copies of the current degree. -/
noncomputable section
open Polynomial Equiv RPH.Joint
open scoped Classical
namespace RPH.GroupComparison
variable {K I : Type} [Field K] [Fintype I] {r : ℕ}

theorem step (d : I → ℕ) (P : I → K[X]) (hp : ∀ i, P i ≠ 0)
    (hd : ∀ i, d i ≤ r) (h : Isolated d P r) :
    let Q := ∏ i : {i // d i < r}, P i.val
    let V := fun i : {i // d i = r} => P i.val
    ∃ e : (∏ i, P i).Gal ≃* (Q.Gal × ((i : {i // d i = r}) → Perm (RootSpace (V i)))),
      (∀ σ, e (restrict (∏ i, P i) σ) = (restrict Q σ, blocks V σ)) ∧
      Function.Surjective (fun σ => (e σ).1) := by
  intro Q V
  let f := restrict (∏ i, P i)
  have hf : Function.Surjective f := restrict_surj _
  let b := (restrict Q).prod (blocks V)
  have hprev (σ τ : Absolute K) :
      (∀ i, d i < r → blocks P σ i = blocks P τ i) ↔ restrict Q σ = restrict Q τ := by
    rw [restrict_eq,← blocks_equal (fun i : {i // d i < r} => P i.val) (fun i => hp i.val)]
    exact ⟨fun g => funext fun i => g i.val i.property,fun g i hi => congrFun g ⟨i,hi⟩⟩
  have he (σ τ : Absolute K) : f σ = f τ ↔ b σ = b τ := by
    rw [show f = restrict (∏ i, P i) from rfl, restrict_eq, ← blocks_equal P hp]
    constructor
    · intro g
      exact Prod.ext ((hprev σ τ).mp (fun i _ => congrFun g i))
        (funext fun i => congrFun g i.val)
    · intro g
      funext i
      rcases (hd i).eq_or_lt with hi|hi
      · exact congrFun (congrArg Prod.snd g) ⟨i,hi⟩
      · exact (hprev σ τ).mpr (congrArg Prod.fst g) i hi
  have hk : f.ker ≤ b.ker := fun σ hσ => by
    rw [MonoidHom.mem_ker,← map_one b,← he,map_one]
    exact hσ
  let g := f.liftOfSurjective hf ⟨b,hk⟩
  have hg (σ) : g (f σ) = b σ := MonoidHom.liftOfRightInverse_comp_apply ..
  have hi : Function.Injective g := by
    intro x y hxy
    obtain ⟨σ,rfl⟩ := hf x
    obtain ⟨τ,rfl⟩ := hf y
    exact (he σ τ).mpr ((hg σ).symm.trans (hxy.trans (hg τ)))
  have hs : Function.Surjective g := by
    rintro ⟨ρ,v⟩
    obtain ⟨σ,rfl⟩ := restrict_surj Q ρ
    let w (i : I) : Perm (RootSpace (P i)) := if hi : d i = r then v ⟨i,hi⟩ else 1
    obtain ⟨τ,ht,hu⟩ := h (w * (blocks P σ)⁻¹)
    refine ⟨f (τ*σ),(hg _).trans (Prod.ext ((hprev _ _).mp ?_) ?_)⟩
    · intro i hi
      rw [map_mul,Pi.mul_apply,ht i hi,one_mul]
    · change blocks V (τ*σ) = v
      funext i
      change blocks P (τ*σ) i.val = v i
      rw [map_mul,Pi.mul_apply,hu i.val i.property,Pi.mul_apply,Pi.inv_apply,inv_mul_cancel_right]
      exact dite_eq_left i.property
  let e := MulEquiv.ofBijective g ⟨hi,hs⟩
  refine ⟨e,hg,fun σ => ⟨e.symm (σ,1),?_⟩⟩
  exact congrArg Prod.fst (e.apply_symm_apply (σ,1))

theorem projection (d : I → ℕ) (hd : ∀ i, 2 ≤ d i ∧ d i ≤ r)
    (c b : Coeff) (u : I → ℤ) (hc : ∀ i a, c (d i) a ≠ 0) (hu : Distinct d u) :
    let P := fun i => generic (factors d hd c b u i)
    let Q := ∏ i : {i // d i < r}, P i.val
    let V := fun i : {i // d i = r} => P i.val
    ∃ e : (∏ i, P i).Gal ≃* (Q.Gal × ((i : {i // d i = r}) → Perm (RootSpace (V i)))),
      (∀ σ, e (restrict (∏ i, P i) σ) = (restrict Q σ, blocks V σ)) ∧
      Function.Surjective (fun σ => (e σ).1) :=
  step d _ (fun i => (sep_factor _ (lt_of_lt_of_le (by decide : 0 < 2) (hd i).1)
    _ _ (hc i)).ne_zero) (fun i => (hd i).2)
      (geometric_isolated geometric d hd c b u hc hu r le_rfl)

end RPH.GroupComparison
