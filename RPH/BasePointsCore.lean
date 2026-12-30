module

public import RPH.BaseModelField
public import RPH.ModelHeightApply
public import RPH.ModelHeightGermMap
public import RPH.ModelGeneric

@[expose] public section


/-! A single sequence of parameter points, independent of the cover or
the projective coordinates. Agreement as germs implies eventual agreement
of points because the coordinate ring is finitely generated. -/
noncomputable section
open Filter CategoryTheory AlgebraicGeometry NumberField OAI.NumberTheory.Vojta
open RPH.GenericGerms RPH.Parameters
open scoped Classical
namespace RPH.ModelHeight.Base
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Base.ring Base.alg Base.ft Base.dom Base.integral Base.op

variable {K E I : Type} [Field K] [Field E] {ρ : K →+* E} {x : I → E}
    (B : Base ρ x) {φ : E →+* Sequences K} {b b' : ℕ → B.R →ₐ[K] K}

def Realizes (φ : E →+* Sequences K) (b : ℕ → B.R →ₐ[K] K) : Prop :=
  ∀ r, emit K (fun n => b n r) = φ (B.ι r)

theorem points (hc : ∀ c, φ (ρ c) = emit K (fun _ => c)) :
    ∃ b, B.Realizes φ b := by
  obtain ⟨b,hb,_⟩ := Model.generic B.ι B.inj φ (fun c => by rw [B.hc,hc])
  exact ⟨b,hb⟩

theorem unique_eventually (hb : B.Realizes φ b) (hb' : B.Realizes φ b') :
    b =ᶠ[atTop] b' := by
  obtain ⟨t,ht⟩ := Algebra.FiniteType.out (R := K) (A := B.R)
  have he : ∀ᶠ n in atTop, ∀ r ∈ (t : Set B.R), b n r = b' n r :=
    (eventually_all_finite t.finite_toSet).mpr fun r _ => emit_eq.mp ((hb r).trans (hb' r).symm)
  exact he.mono fun _ h => AlgHom.ext_of_adjoin_eq_top ht fun _ h' => h _ h'

theorem coordinates [Finite I] (hb : B.Realizes φ b) (u : ℕ → I → K)
    (hu : ∀ i, φ (x i) = emit K (fun n => u n i)) :
    ∀ᶠ n in atTop, ∀ i, b n (B.u i) = u n i := by
  refine eventually_all.mpr fun i => emit_eq.mp ?_
  rw [hb _,B.hu,hu]

theorem nonzero (hb : B.Realizes φ b) (r : B.R) (hr : r ≠ 0) :
    ∀ᶠ n in atTop, b n r ≠ 0 := by
  apply unit_nonzero
  rw [hb r]
  exact (isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ B.inj).mpr hr)).map _

theorem avoids [NumberField K] (hb : B.Realizes φ b) (Z : Set B.X)
    (hc : IsClosed Z) (hn : Z ≠ Set.univ) :
    ∀ᶠ n in atTop, supp (chartPoint B.i B.hi (b n)).val ∉ Z :=
  Model.avoids B.i b (B.nonzero hb) (algebraMap K K) (IsLocalRing.closedPoint K) Z hc hn

/-- The same realization on a smaller principal open. The maps at the
discarded indices are filled in with any one good point. -/
theorem local_points (hb : B.Realizes φ b) (a : B.R) (ha : B.ι a ≠ 0) :
    ∃ (e : Localization.Away a →+* E) (q : ℕ → Localization.Away a →+* K),
      spMap e ≫ restrictChart a = spMap B.ι ∧
      (∀ᶠ n in atTop, spMap (q n) ≫ restrictChart a = spMap (b n).toRingHom) ∧
      ∀ r, emit K (fun n => q n r) = φ (e r) := by
  let e : Localization.Away a →+* E := IsLocalization.Away.lift a (isUnit_iff_ne_zero.mpr ha)
  have he : e.comp (algebraMap B.R (Localization.Away a)) = B.ι :=
    RingHom.ext (IsLocalization.Away.lift_eq a (isUnit_iff_ne_zero.mpr ha))
  have hn := B.nonzero hb a (fun h => ha (by rw [h,map_zero]))
  obtain ⟨k,hk⟩ := hn.exists
  let t (n : ℕ) := if b n a ≠ 0 then n else k
  have ht (n : ℕ) : IsUnit ((b (t n)).toRingHom a) := by
    change IsUnit (b (t n) a)
    rw [isUnit_iff_ne_zero]
    unfold t
    split <;> assumption
  let q (n) : Localization.Away a →+* K := IsLocalization.Away.lift a (ht n)
  have hq : ∀ᶠ n in atTop,
      (q n).comp (algebraMap B.R (Localization.Away a)) = (b n).toRingHom := by
    filter_upwards [hn] with n h
    exact RingHom.ext fun r => (IsLocalization.Away.lift_eq a (ht n) r).trans (by simp [t,h])
  refine ⟨e,q,by rw [restrictChart,Bounded.sp_comp,he],?_,?_⟩
  · filter_upwards [hq] with n h
    rw [restrictChart,Bounded.sp_comp,h]
  have eq : (emit K).comp (RingHom.pi q) = φ.comp e := by
    apply IsLocalization.ringHom_ext (Submonoid.powers a)
    rw [RingHom.comp_assoc,RingHom.comp_assoc,he]
    apply RingHom.ext
    intro r
    exact (emit_eq.mpr (hq.mono fun n h => DFunLike.congr_fun h r)).trans (hb r)
  exact fun r => DFunLike.congr_fun eq r

end RPH.ModelHeight.Base
