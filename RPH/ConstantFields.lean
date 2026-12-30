module

public import RPH.AlgebraicImage
public import RPH.ConstantMove

@[expose] public section


/-! Changes of constants on rational function fields. -/
noncomputable section
open scoped Classical
open MvPolynomial IntermediateField
namespace RPH.Constants
variable {d s : ℕ} {K L M : Type} [Field K] [Field L] [Field M]

abbrev pol (p : Params s K) : Functions s K :=
  algebraMap (Params s K) (Functions s K) p

def changeField (s : ℕ) (ι : K →+* L) : Functions s K →+* Functions s L :=
  IsFractionRing.lift (g := (algebraMap (Params s L) (Functions s L)).comp (MvPolynomial.map ι))
    ((IsFractionRing.injective _ _).comp (MvPolynomial.map_injective ι ι.injective))

theorem change_pol (ι : K →+* L) (p : Params s K) :
    changeField s ι (pol p) = pol (MvPolynomial.map ι p) :=
  IsFractionRing.lift_algebraMap _ p

theorem change_scalar (ι : K →+* L) (x : K) :
    changeField s ι (algebraMap K _ x) = algebraMap L _ (ι x) := by
  change changeField s ι (pol (C x)) = pol (C (ι x))
  rw [change_pol, map_C]

theorem change_comp (ι : K →+* L) (σ : L →+* M) (x : Functions s K) :
    changeField s σ (changeField s ι x) = changeField s (σ.comp ι) x := by
  obtain ⟨p,q,_,rfl⟩ := IsFractionRing.div_surjective (Params s K) x
  change changeField s σ (changeField s ι (pol p / pol q)) = changeField s _ (pol p / pol q)
  simp only [map_div₀, change_pol, MvPolynomial.map_map]

theorem change_point (ι : K →+* L) (Y : Fin d → Functions s K)
    (p : Params d K) :
    changeField s ι (aeval Y p) =
      aeval (fun i => changeField s ι (Y i)) (MvPolynomial.map ι p) := by
  have h : (changeField s ι).comp (aeval Y : Params d K →ₐ[K] _).toRingHom =
      (aeval (fun i => changeField s ι (Y i)) : Params d L →ₐ[L] _).toRingHom.comp
        (MvPolynomial.map ι) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [change_scalar]
    · intro i
      simp
  exact DFunLike.congr_fun h p

theorem change_indep (ι : K →+* L) {Y : Fin d → Functions s K}
    (hy : AlgebraicIndependent L (fun i => changeField s ι (Y i))) :
    AlgebraicIndependent K Y := by
  rw [algebraicIndependent_iff_injective_aeval] at hy ⊢
  intro p q hp
  exact MvPolynomial.map_injective ι ι.injective
    (hy (by rw [← change_point, ← change_point, hp]))

theorem change_adjoin (ι : K →+* L) (Y : Fin d → Functions s K)
    {x : Functions s K} (h : x ∈ adjoin K (Set.range Y)) :
    changeField s ι x ∈ adjoin L (Set.range fun i => changeField s ι (Y i)) := by
  induction h using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    exact subset_adjoin _ _ ⟨i,rfl⟩
  | algebraMap a => rw [change_scalar]; exact IntermediateField.algebraMap_mem _ _
  | add x y hx hy hi hj => rw [map_add]; exact add_mem hi hj
  | inv x hx hi => rw [map_inv₀]; exact inv_mem hi
  | mul x y hx hy hi hj => rw [map_mul]; exact mul_mem hi hj

theorem change_algebraic (ι : K →+* L) (Y : Fin d → Functions s K)
    {x : Functions s K} (h : IsAlgebraic (adjoin K (Set.range Y)) x) :
    IsAlgebraic (adjoin L (Set.range fun i => changeField s ι (Y i))) (changeField s ι x) := by
  let A := adjoin K (Set.range Y)
  let B := adjoin L (Set.range fun i => changeField s ι (Y i))
  let f : A →+* B :=
    ((changeField s ι).comp (algebraMap A _)).codRestrict B (fun a => change_adjoin ι Y a.property)
  exact h.ringHom_of_comp_eq f (changeField s ι) f.injective rfl

theorem map_pullback [NumberField K] {k : ℕ} {a : Fin k → ℝ} (f : Frame a K)
    (π : (Fin k → K) →ₗ[K] (Fin d → K)) (c N : ℕ) :
    (fun i => changeField f.s f.incl.toRingHom (Image.overField f π c N (RingHom.id K) i)) =
      f.pullback π c N := by
  funext i
  simp only [Image.overField, Image.coordinates, Image.laurent_generic, Frame.pullback,
    map_sum, map_mul, map_prod, change_scalar, map_zpow₀, map_pow, RingHom.id_apply]
  change (∑ u ∈ f.support, algebraMap ℂ _ (f.incl (f.projected π c u i)) *
    ∏ j, (changeField f.s f.incl.toRingHom (pol (X j)) ^ N) ^ u j) = _
  simp only [change_pol, map_X]

end RPH.Constants
