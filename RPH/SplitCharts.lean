module

public import RPH.SplitPower
public import RPH.SplitLoops

@[expose] public section


/-! The actual complex points of the Laurent ring, their topology of
pointwise convergence and the map of points of the power substitution. -/
noncomputable section
open scoped Classical
open RPH.Laurent RPH.GenericLaurent RPH.GenericTranslation RPH.LaurentNormal
open AddMonoidAlgebra
namespace RPH.Splitting

def PointChart {R X : Type} [CommRing R] [Algebra ℂ R] [TopologicalSpace X]
    (ev : X → R →ₐ[ℂ] ℂ) : Prop :=
  Function.Bijective ev ∧ ∀ (Y : Type) [TopologicalSpace Y] (f : Y → X),
    Continuous f ↔ ∀ r, Continuous fun y => ev (f y) r

variable {s l : ℕ}

theorem connected (s l : ℕ) : PathConnectedSpace (Space s l) := by
  let _ : PathConnectedSpace Punctured :=
    Complex.isAddQuotientCoveringMap_exp.surjective.pathConnectedSpace
      Complex.isAddQuotientCoveringMap_exp.continuous
  infer_instance

def characterAt (x : Space s l) (u : Fin s → ℤ) : ℂ :=
  ∏ i, (x.1 i).val ^ u i

theorem characterAt_add (x : Space s l) (u v : Fin s → ℤ) :
    characterAt x (u+v) = characterAt x u * characterAt x v := by
  simp only [characterAt,Pi.add_apply,zpow_add₀ (x.1 _).property,Finset.prod_mul_distrib]

theorem characterAt_zero (x : Space s l) : characterAt x 0 = 1 := by simp [characterAt]

def point (x : Space s l) : RingOf ℂ s l →ₐ[ℂ] ℂ where
  __ := evalRing (RingHom.id _) (characterAt x) x.2 (characterAt_zero x) (characterAt_add x)
  commutes' := fun _ => eval_constant _ _ _ _ _ _

def generator (l : ℕ) (i : Fin s) : RingOf ℂ s l := torusMon ℂ l (Pi.single i 1)

theorem generator_unit (l : ℕ) (i : Fin s) : IsUnit (generator l i) := by
  let u : Fin s → ℤ := Pi.single i 1
  apply isUnit_iff_exists_inv.mpr
  refine ⟨torusMon ℂ l (-u),?_⟩
  change single (exponent u 0) (1 : ℂ) * single (exponent (-u) 0) (1 : ℂ) = _
  rw [single_mul_single,one_mul,one_def]
  have h : exponent u (0 : Fin l → ℕ) + exponent (-u) 0 = 0 := by
    change exponent (u + -u) (0 : Fin l → ℕ) = _
    rw [add_neg_cancel]; rfl
  rw [h]

theorem point_torus (x : Space s l) (u : Fin s → ℤ) :
    point x (torusMon ℂ l u) = characterAt x u := eval_torus _ _ _ _ _ _

theorem point_generator (x : Space s l) (i : Fin s) :
    point x (generator l i) = (x.1 i).val := by
  rw [generator,point_torus,characterAt,Finset.prod_eq_single i]
  · simp
  · intro j _ h
    simp [h]
  · simp

theorem point_affine (x : Space s l) (i : Fin l) :
    point x (affineMon ℂ s i) = x.2 i := eval_affine _ _ _ _ _ _

theorem ext_points {f g : RingOf ℂ s l →ₐ[ℂ] ℂ}
    (ht : ∀ i, f (generator l i) = g (generator l i))
    (hz : ∀ i, f (affineMon ℂ s i) = g (affineMon ℂ s i)) : f = g := by
  have he : f.toRingHom.comp (embed ℂ s l) = g.toRingHom.comp (embed ℂ s l) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change f (mapDomain (shift s l) (single 0 c)) = g (mapDomain (shift s l) (single 0 c))
      rw [mapDomain_single,map_zero]
      exact (f.commutes c).trans (g.commutes c).symm
    · rintro (i|i)
      · rw [RingHom.comp_apply,RingHom.comp_apply,embed_torus]
        exact ht i
      · rw [RingHom.comp_apply,RingHom.comp_apply,embed_affine]
        exact hz i
  have hp (p : Pol ℂ s l) : f (embed ℂ s l p) = g (embed ℂ s l p) := DFunLike.congr_fun he p
  apply AlgHom.ext
  intro x
  obtain ⟨a,b,hb,hx⟩ := represent x
  apply mul_right_cancel₀ (hb.map f).ne_zero
  rw [← map_mul,hx,hp,hp,← map_mul,hx]

theorem point_bijective (s l : ℕ) : Function.Bijective (point (s := s) (l := l)) := by
  constructor
  · intro x y h
    apply Prod.ext
    · exact funext fun i => Subtype.ext (by rw [← point_generator, ← point_generator,h])
    · exact funext fun i => by rw [← point_affine,← point_affine,h]
  · intro f
    let x : Space s l := (fun i => ⟨f (generator l i),((generator_unit l i).map f).ne_zero⟩,
                          fun i => f (affineMon ℂ s i))
    exact ⟨x,ext_points (point_generator x) (point_affine x)⟩

theorem continuous_point (r : RingOf ℂ s l) : Continuous fun x : Space s l => point x r := by
  induction r using AddMonoidAlgebra.induction_linear with
  | zero => simp only [map_zero]; exact continuous_const
  | add _ _ ha hb =>
    simp only [map_add]
    exact ha.add hb
  | single v c =>
    change Continuous fun x : Space s l =>
      evalRing (RingHom.id _) (characterAt x) x.2 (characterAt_zero x)
        (characterAt_add x) (single v c)
    simp only [eval_single,mon,powProduct,characterAt]
    apply continuous_const.mul
    apply Continuous.mul
    · apply continuous_finsetProd
      intro i _
      exact (show Continuous fun x : Space s l => (x.1 i).val by fun_prop).zpow₀ _
        (fun x => Or.inl (x.1 i).property)
    · exact continuous_finsetProd _ fun _ _ => by fun_prop

theorem point_chart (s l : ℕ) : PointChart (point (s := s) (l := l)) := by
  refine ⟨point_bijective s l, fun Y _ f => ⟨fun hf r => (continuous_point r).comp hf,?_⟩⟩
  intro h
  apply continuous_prodMk.mpr
  constructor
  · apply continuous_pi
    intro i
    apply Continuous.subtype_mk
    simpa only [point_generator] using h (generator l i)
  · apply continuous_pi
    intro i
    simpa only [point_affine] using h (affineMon ℂ s i)

def powerAlg (s l n : ℕ) : RingOf ℂ s l →ₐ[ℂ] RingOf ℂ s l where
  __ := raise ℂ s l n
  commutes' x := by
    change mapDomain (scale s l n) (single 0 x) = single 0 x
    rw [mapDomain_single,map_zero]

theorem power_point (n : ℕ) (x : Space s l) :
    point (powerMap s l n x) = (point x).comp (powerAlg s l n) := by
  apply ext_points
  · intro i
    rw [point_generator,AlgHom.comp_apply]
    change (x.1 i).val ^ n = point x (mapDomain (scale s l n)
      (single (exponent (Pi.single i 1) 0) (1 : ℂ)))
    rw [mapDomain_single]
    change _ = point x (torusMon ℂ l (n • Pi.single i 1))
    rw [point_torus,characterAt,Finset.prod_eq_single i]
    · simp
    · intro j _ h
      simp [h]
    · simp
  · intro i
    rw [point_affine,AlgHom.comp_apply]
    change x.2 i = point x (mapDomain (scale s l n)
      (single (exponent 0 (Pi.single i 1)) (1 : ℂ)))
    rw [mapDomain_single]
    change _ = point x (single (exponent (n • (0 : Fin s → ℤ)) (Pi.single i 1)) (1 : ℂ))
    rw [smul_zero]
    exact (point_affine x i).symm

end RPH.Splitting
