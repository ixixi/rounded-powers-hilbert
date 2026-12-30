module

public import RPH.LocalPermutationRootArc

@[expose] public section


/-! Rotation of the distinguished block at the base point of the generating system. -/
noncomputable section
open Polynomial Equiv RPH.RationalCover RPH.LabelTransport
open RPH.Meridian (Radius Based)
open scoped Classical unitInterval
namespace RPH.LocalPermutation

variable {V : Finset ℂ} {v : ↥V} {t : Base V} {N d m : ℕ} {f : ℂ[X]}
    {L : Type*} {ζ : ℂ}

theorem rotated_point (hζ : IsPrimitiveRoot ζ N)
    (g : Regular (power f N) (power 1 N) V m)
    (b : Based t v) (A : C(I,ℂ)) (ha : ∀ u, f.eval (A u ^ N) = (b.radius.circle u).val)
    (he : A 1 = ζ * A 0) :
    ∃ y : Fiber (power f N) (power 1 N) V t,
      (g.covering.monodromyPerm t b.cls y).val = multiply hζ y.val := by
  let R := b.radius
  have hq (u : I) : (power (1:ℂ[X]) N).eval (A u) ≠ 0 := by simp
  have hv (u : I) : (power f N).eval (A u) / (power 1 N).eval (A u) = (R.circle u).val :=
    by simpa only [power_eval,eval_one,div_one] using ha u
  let B : C(I,Total (power f N) (power 1 N) V) :=
    ⟨fun u => (mkFiber (R.circle u) (A u) (hq u) (hv u)).val,A.continuous.subtype_mk _⟩
  have hB : projection (power f N) (power 1 N) V ∘ B = R.circle :=
    funext fun u => Subtype.ext (hv u)
  let x : Fiber (power f N) (power 1 N) V R.start :=
    ⟨B 0,(congrFun hB 0).trans R.circle.source⟩
  let F := along g.covering b.stem
  obtain ⟨y,hy⟩ := F.surjective x
  let z : Fiber (power f N) (power 1 N) V t :=
    ⟨multiply hζ y.val,(multiply_projection hζ y.val).trans y.property⟩
  have hc : (F z).val = multiply hζ (F y).val :=
    (transport g.covering g.covering (multiply hζ)
      ((continuous_const.mul continuous_subtype_val).subtype_mk _)
      (multiply_projection hζ) (.mk b.stem) y z rfl).symm
  refine ⟨y,congrArg Subtype.val (show g.covering.monodromyPerm t b.cls y = z from ?_)⟩
  apply F.injective
  apply Subtype.ext
  rw [hc,show F (g.covering.monodromyPerm t b.cls y) =
    g.covering.monodromy (.mk R.circle) (F y) from stem _ b y,hy]
  rw [g.covering.monodromy_eq_apply_one (Γ := B) hB (show B 0 = x.val from rfl)]
  exact Subtype.ext he

variable [NeZero N]

theorem rotated_sheet (hζ : IsPrimitiveRoot ζ N)
    (g : Regular (power f N) (power 1 N) V m)
    (e : L ≃ Fiber f 1 V t) (b : Based t v) (A : C(I,ℂ))
    (ha : ∀ u, f.eval (A u ^ N) = (b.radius.circle u).val) (he : A 1 = ζ * A 0) :
    ∃ s, powerAction g e b.cls s = rotate hζ (values e) s := by
  obtain ⟨y,hy⟩ := rotated_point hζ g b A ha he
  refine ⟨powerSheets N e y,?_⟩
  change (powerSheets N e).permCongr _ _ = _
  rw [permCongr_apply,symm_apply_apply]
  apply (powerSheets N e).symm.injective
  rw [symm_apply_apply]
  exact Subtype.ext hy

theorem rotate_orbit {x : L → ℂ} (hζ : IsPrimitiveRoot ζ N)
    (hx : ∀ i, x i ≠ 0) (s t : RootSheets N x) (ht : t.val.1 = s.val.1) :
    ∃ k : ℕ, k < N ∧ t = (rotate hζ x ^ k) s := by
  have hn : s.val.2 ≠ 0 := by
    intro hz
    exact hx s.val.1 (s.property.symm.trans (by rw [hz,zero_pow (NeZero.ne N)]))
  obtain ⟨a,_,ha⟩ := residue hζ s.val.2 t.val.2 hn (by rw [s.property,t.property,ht])
  have hp (r : ℕ) : ((rotate hζ x ^ r) s).val = (s.val.1,s.val.2 * ζ^r) := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ',Perm.mul_apply]
      change (((rotate hζ x ^ r) s).val.1,ζ * ((rotate hζ x ^ r) s).val.2) = _
      rw [ih,pow_succ]
      simp only [Prod.mk.injEq,true_and]
      ring
  refine ⟨a.val,a.val_lt,?_⟩
  apply Subtype.ext
  rw [hp,ha,← ht]

theorem all_rotations {x : L → ℂ} (hζ : IsPrimitiveRoot ζ N)
    (hx : ∀ i, x i ≠ 0) {τ : Perm (RootSheets N x)}
    (hc : Commute τ (rotate hζ x)) {s : RootSheets N x} (he : τ s = rotate hζ x s)
    (t : RootSheets N x) (ht : t.val.1 = s.val.1) : τ t = rotate hζ x t := by
  obtain ⟨k,_,ht'⟩ := rotate_orbit hζ hx s t ht
  rw [ht',← Perm.mul_apply,← Perm.mul_apply,(hc.pow_right k).eq,
    (Commute.refl (rotate hζ x) |>.pow_right k).eq,Perm.mul_apply,Perm.mul_apply,he]

end RPH.LocalPermutation
