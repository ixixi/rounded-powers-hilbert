module

public import RPH.PointReflect

@[expose] public section


/-! The whole translated Laurent image, with all free coordinates.
The exceptional set includes all of the bad progression. -/
noncomputable section
open scoped Classical
open RPH.Series RPH.Laurent RPH.GenericLaurent RPH.Constants
  RPH.Projection RPH.RegularConstants RPH.GenericBack Multiplicative
namespace RPH.Pointwise
variable {k p l c n : ℕ} {K : Type} [Field K] [NumberField K]
  {a : ℕ → Fin k → ℝ} (f : LocalFrame a K) (P : Split (f.W c) p l)

def coordinatesAt (b : Fin p → K) (n : ℕ) (i : Fin k) : RingOf K f.s l :=
  Splitting.power f.s l (RingHom.id K) n (GenericBack.coordinates f P (RingHom.id K) b i)

theorem bad (b : Fin p → K) (h : ¬ RegularMap (f.pullback P.π c n)) :
    ¬ psiTest f P (RingHom.id K) b n := by
  intro H
  apply h
  let B := Functions l K
  let ι := algebraMap K B
  let σ := f.incl.toRingHom
  let Y := Image.overFieldAt f P.π c n (RingHom.id K)
  have he : (fun j => changeField f.s ι (Y j)) =
      Image.overFieldAt f P.π c n ι := by
    funext j
    simp only [Y,Image.overFieldAt,Image.coordinatesAt,Image.laurent_generic,
      map_sum,map_mul,map_prod,change_scalar,map_zpow₀,map_pow,RingHom.id_apply]
    simp only [show ∀ j : Fin f.s, changeField f.s ι (pol (MvPolynomial.X j)) =
      pol (MvPolynomial.X j) from fun j => by rw [change_pol,MvPolynomial.map_X]]
  rw [← map_pullbackAt f P.π c n]
  refine Pointwise.reflect P σ ι b Y (Image.overFieldAt f P.π c n ι) he
    (GenericCoordinate.free K l) ⟨H.1,?_⟩
  intro x hx
  obtain ⟨u,rfl⟩ := H.2 x hx
  exact u.property

theorem chart_thin (b : Fin p → K) (hn : 0 < n) (h : ¬ RegularMap (f.pullback P.π c n)) :
    Covers.GeometricThin K (image (coordinatesAt f P b n)) := by
  let T := RingOf K f.s l
  let B := Functions l K
  let A := Ambient K f.s l
  let alg : Algebra K A := ((algebraMap B A).comp (algebraMap K B)).toAlgebra
  let _ := (Splitting.generic K f.s l).toAlgebra
  let _ : SMul K A := alg.toSMul
  have : IsFractionRing T A := chart_field K f.s l
  have : IsIntegrallyClosed T := LaurentNormal.normal K f.s l
  let _ := IsScalarTower.of_algebraMap_eq (R := K) (S := T) (A := A) (fun a =>
    (eval_constant _ _ _ _ _ _).symm)
  refine thin _ (psi f P (RingHom.id K) b n) ?_ ?_
  · intro i
    have ht := powered_coordinates f P (RingHom.id K) b (RingHom.id K) n _
      (Splitting.powered f.s l (RingHom.id K) hn) i
    rw [Splitting.substitution_apply] at ht
    exact ht
  intro hg
  exact bad f P b h ⟨hg.1,fun x hx => ⟨⟨x,hg.2 x hx⟩,rfl⟩⟩

theorem lift_coordinate (b : Fin p → K) (x : Fin k → K)
    (t : Multiplicative (Fin f.s → ℤ) →* Kˣ)
    (h : P.π x = b + ∑ u ∈ f.support, ((t (ofAdd u) : K) ^ n) • f.projected P.π c u) :
    x ∈ image (coordinatesAt f P b n) := by
  let y := fun u => (t (ofAdd u) : K)
  have h₁ : y 0 = 1 := by simp [y]
  have h₂ : ∀ u v, y (u+v) = y u * y v := fun u v => by simp [y]
  let e := evalRing (RingHom.id K) y (x ∘ P.pick) h₁ h₂
  refine ⟨{ e with commutes' := fun a => eval_constant _ _ _ _ _ a },fun i => ?_⟩
  let g := e.comp (Splitting.power f.s l (RingHom.id K) n)
  have hg (u : K) : g (algebraMap K _ u) = u := by
    rw [show g = e.comp _ from rfl,RingHom.comp_apply,Splitting.power_scalar]
    exact eval_constant _ _ _ _ _ _
  have ht (u : Fin f.s → ℤ) : g (torusMon K l u) = (t (ofAdd u) : K) ^ n := by
    simp only [g,RingHom.comp_apply,Splitting.power_torus,e,eval_torus,y,ofAdd_nsmul,map_pow,
      Units.val_pow_eq_pow_val]
  have he (j : Fin p) : g (GenericBack.projected f P (RingHom.id K) j + algebraMap K _ (b j)) =
      P.π x j := by
    simp only [h,map_add,GenericBack.projected,map_sum,map_mul,hg,ht,Pi.add_apply,
      Finset.sum_apply,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    rw [add_comm]
    simp only [mul_comm]
  have hz (j : Fin l) : g (affineMon K f.s j) = x (P.pick j) := by
    simp only [g,RingHom.comp_apply,Splitting.power_affine,e,eval_affine,Function.comp_apply]
  change g (GenericBack.coordinates f P (RingHom.id K) b i) = x i
  rw [GenericBack.coordinates,map_recover]
  have hh : g.comp ((algebraMap K _).comp (RingHom.id K)) = RingHom.id K := RingHom.ext hg
  rw [hh]
  simpa only [recover,Function.comp_apply,he,hz,RingHom.id_apply] using
    recover_apply P (RingHom.id K) x i

theorem translated_thin (b : Fin p → K) (hn : 0 < n) (h : ¬ RegularMap (f.pullback P.π c n)) :
    PolyThin ℚ (f.imageSet P.π c n b) := by
  have H := Extension.descent (B := ℚ) (chart_thin f P b hn h)
  apply PolyThin.subset (Covers.lattice H)
  rintro x ⟨t,ht⟩
  change Extension.includePoint K (Covers.coords ℚ x) ∈ image (coordinatesAt f P b n)
  rw [show Extension.includePoint K (Covers.coords ℚ x) = (fun i => (x i : K)) from
    funext fun i => by simp [Extension.includePoint,Covers.coords]]
  exact lift_coordinate f P b _ t ht

theorem necessity {z : ℕ → Fin k → ℤ} (hz : BoundedRoundingAt a z) (hu : Covers.UH ℚ z) :
    f.Good := by
  intro c hc
  obtain ⟨p,l,_,_,⟨P⟩⟩ := LocalProjection.frame_coordinates f c
  rw [GeometricField.one_projectionAt f c P]
  intro n hn
  by_contra hb
  have hfin : (Set.range (fun m => f.shift P.π c z (m*n))).Finite := by
    apply (f.finite_shifts P.π P.kernel hz).subset
    rintro _ ⟨m,rfl⟩
    exact ⟨m*n,rfl⟩
  have hinj : Function.Injective (fun m => f.M*(m*n)+c) := by
    intro i j hij
    exact Nat.eq_of_mul_eq_mul_right hn
      (Nat.eq_of_mul_eq_mul_left f.pos (Nat.add_right_cancel hij))
  exact not_uh_of_finite_shifts hinj hfin _ (fun b => translated_thin f P b hn hb)
    (f.progression_mem P.π c n z) (Covers.uh_iff.mp hu)

end RPH.Pointwise
