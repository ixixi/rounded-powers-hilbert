module

public import RPH.LocalPermutationPairArc

@[expose] public section


/-! Every regular deck permutation on a reciprocal block is induced by
a continuous symmetry of the actual composite. -/
noncomputable section
open Polynomial Equiv RPH.RationalCover RPH.LabelTransport
open RPH.Meridian (Based)
open scoped Classical unitInterval
namespace RPH.LocalPermutation

variable {V W : Finset ℂ} {t : Base V} {N : ℕ} {f : ℂ[X]} {ζ : ℂ} {L : Type*}

theorem pair_commutes [NeZero N] (hζ : IsPrimitiveRoot ζ N)
    (hw : Over f V W) (g : IsCoveringMap (hw.project N)) (e : L ≃ Fiber f 1 V t)
    (γ : FundamentalGroup (Base V) t) (k : pairGroup hζ (values e)) :
    Commute (pairedAction hw (NeZero.pos N) g e γ) k.val := by
  obtain ⟨b,c,hc,h⟩ := normal_form hζ k.property
  let E := Total (pairP N) (pairQ N) W
  let d := fun z : E => branch b z.val * c
  have hN := NeZero.pos N
  have hn : c ≠ 0 := by
    intro he
    exact zero_ne_one ((zero_pow hN.ne' : (0:ℂ)^N = 0).symm.trans (he ▸ hc))
  have hd (z : E) : (pairQ N).eval (d z) ≠ 0 := by
    rw [pairQ,power_eval,eval_X]
    exact pow_ne_zero _ (mul_ne_zero (branch_ne _ (pair_ne hN z)) hn)
  have he (z : E) : (d z)^N + ((d z)^N)⁻¹ = z.val^N + (z.val^N)⁻¹ := by
    dsimp only [d]
    rw [mul_pow,hc,mul_one,branch_pow,branch_sum]
  let D : E → E := fun z => ⟨d z,hd z,by
    have hy := z.property.2
    rw [pair_ratio (hd z),he,← pair_ratio z.property.1]
    exact hy⟩
  have hD : Continuous D := by
    have hh : Continuous (fun z : E => branch b z.val) := by
      cases b
      · exact continuous_subtype_val
      · exact continuous_subtype_val.inv₀ (pair_ne hN)
    exact (hh.mul continuous_const).subtype_mk _
  have hP (z : E) : hw.project N (D z) = hw.project N z := by
    apply Subtype.ext
    rw [hw.project_eval,hw.project_eval]
    exact congrArg f.eval (he z)
  refine commutes g D hD hP (hw.pairSheets N hN e) k.val ?_ γ
  intro y
  apply Subtype.ext
  change branch b y.val.val * c = (k.val (hw.pairSheets N hN e y)).val.2
  rw [h]
  rfl

theorem moved_pair (hw : Over f V W) (g : IsCoveringMap (hw.project N))
    (hN : 0 < N) (e : L ≃ Fiber f 1 V t) {v : ↥V} (b : Based t v) (A : C(I,ℂ))
    (ha : ∀ u, A u ≠ 0 ∧ f.eval (A u ^ N + (A u ^ N)⁻¹) = (b.radius.circle u).val)
    (he : A 0 ^ N ≠ A 1 ^ N) :
    ∃ s, pairedAction hw hN g e b.cls s ≠ s := by
  let R := b.radius
  have hq (u : I) : (pairQ N).eval (A u) ≠ 0 := by
    rw [pairQ,power_eval,eval_X]
    exact pow_ne_zero _ (ha u).1
  have hu (u : I) : A u ∈ locus (pairP N) (pairQ N) W := by
    refine ⟨hq u,?_⟩
    rw [pair_ratio (hq u),hw,(ha u).2]
    exact (R.circle u).property
  let B : C(I,Total (pairP N) (pairQ N) W) :=
    ⟨fun u => ⟨A u,hu u⟩,A.continuous.subtype_mk hu⟩
  have hB : hw.project N ∘ B = R.circle := by
    funext u
    apply Subtype.ext
    rw [Function.comp_apply,hw.project_eval]
    exact (ha u).2
  let x : ↥(hw.project N ⁻¹' {R.start}) := ⟨B 0,(congrFun hB 0).trans R.circle.source⟩
  let F := along g b.stem
  obtain ⟨y,hy⟩ := F.surjective x
  let M := hw.pairSheets N hN e
  refine ⟨M y,?_⟩
  intro h
  change M.permCongr (g.monodromyPerm t b.cls) (M y) = M y at h
  rw [permCongr_apply,symm_apply_apply] at h
  have eq := stem g b y
  rw [M.injective h,hy] at eq
  have hh := congrArg Subtype.val eq
  rw [g.monodromy_eq_apply_one (Γ := B) hB (show B 0 = x.val from rfl)] at hh
  exact he (congrArg (fun z => z.val^N) hh)

end RPH.LocalPermutation
