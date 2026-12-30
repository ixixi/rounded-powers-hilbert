module

public import RPH.GroupRestriction

@[expose] public section


/-! Keeping independent parameters in the ground field throughout the
induction does not alter the action on the earlier splitting field. -/
noncomputable section
open Polynomial Equiv RPH.Groups
open scoped Classical
namespace RPH.Joint
variable {K L I : Type} [Field K] [Field L] [Fintype I]

theorem unchanged_action (P : I → K[X]) (hP : ∀ i, P i ≠ 0) (f : K →+* L)
    (hs : Function.Surjective (blocks (fun i => (P i).map f))) :
    SameAction (∏ i, P i) ((∏ i, P i).map f) := by
  let Q := ∏ i, P i
  let W (i : Option I) := i.elim Q P
  obtain ⟨e,he⟩ := restrict_permutations W f
  have hh (σ : Absolute K) (τ : Absolute L)
      (h : (e none).permCongr (rootAction Q σ) = rootAction (Q.map f) τ)
      (x : RootSpace Q) : (e none (rootAction Q σ x)).val = τ (e none x).val := by
    have h' := DFunLike.congr_fun h (e none x)
    have h₁ := congrArg (fun z : RootSpace Q => (e none) (rootAction Q σ z))
      ((e none).symm_apply_apply x).symm
    exact congrArg Subtype.val (h₁.trans h')
  refine ⟨e none,fun σ => ?_,fun τ => ?_⟩
  · obtain ⟨τ,hτ⟩ := hs fun i => (e (some i)).permCongr (blocks P σ i)
    obtain ⟨ρ,hρ⟩ := he τ
    have hb : blocks P ρ = blocks P σ :=
      funext fun i => (e (some i)).permCongr.injective ((hρ (some i)).trans (congrFun hτ i))
    have ha : rootAction Q ρ = rootAction Q σ := (blocks_equal P hP ρ σ).mp hb
    exact ⟨τ,hh σ τ (by rw [← ha]; exact hρ none)⟩
  · obtain ⟨σ,hσ⟩ := he τ
    exact ⟨σ,hh σ τ (hσ none)⟩

variable {n k : ℕ}

theorem add_parameters (h : n ≤ k) :
    ∃ f : Functions n ℚ →+* Functions k ℚ,
      ∀ (d : ℕ) (hd : d ≤ n) (c b : Fin d → ℤ),
        (generic (factor hd c b)).map f = generic (factor (hd.trans h) c b) := by
  let g : Params n ℚ →+* Params k ℚ := (MvPolynomial.rename (Fin.castLE h)).toRingHom
  let G := (algebraMap (Params k ℚ) (Functions k ℚ)).comp g
  have hG : Function.Injective G := (IsFractionRing.injective _ _).comp
    (MvPolynomial.rename_injective _ (Fin.castLE_injective h))
  refine ⟨IsFractionRing.lift hG,fun d hd c b => ?_⟩
  simp only [generic,factor,monic_map,map_add,map_mul,map_intCast,
    IsFractionRing.lift_algebraMap,G,RingHom.comp_apply,g,AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom,MvPolynomial.rename_X]
  rfl

end RPH.Joint
