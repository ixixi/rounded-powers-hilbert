module

public import RPH.LocalPermutationBranch
public import RPH.LabelTransportPaired

@[expose] public section


/-! Labelling the actual sheets and their action, keeping the lower fibre fixed. -/
noncomputable section
open Polynomial Equiv RPH.RationalCover RPH.LabelTransport
open RPH.Meridian (Based)
open scoped Classical
namespace RPH.LocalPermutation

variable {E : Type} [TopologicalSpace E] {V W : Finset ℂ} {π : E → Base V}
    {p q f : ℂ[X]} {d N k : ℕ} {v : ↥V} {t : Base V}
    {L S : Type*} [DecidableEq L]

def Swap (h : Regular p q V d) (e : L ≃ Fiber p q V t) (tag : S → L)
    (ρ : FundamentalGroup (Base V) t →* Perm S) (γ : FundamentalGroup (Base V) t) : Prop :=
  ∃ u w : L, u ≠ w ∧ (∀ i, h.covering.monodromyPerm t γ (e i) = e (swap u w i)) ∧
    (∀ s, tag s ≠ u → tag s ≠ w → ρ γ s = s) ∧ ∀ s, ρ γ (ρ γ s) = s

def Only (tag : S → L) (ρ : FundamentalGroup (Base V) t →* Perm S)
    (γ : FundamentalGroup (Base V) t) : Prop :=
  ∃ w : L, ∀ s, tag s ≠ w → ρ γ s = s

theorem Crossing.relabel {h : Regular p q V d} {D : Tower p q π}
    {e : L ≃ Fiber p q V t} {γ : FundamentalGroup (Base V) t} (ha : Crossing h D e γ)
    (F : ↥(π ⁻¹' {t}) ≃ S) (tag : S → L) (he : ∀ y, tag (F y) = e.symm (D.block y)) :
    Swap h e tag (action (D.cov.monodromyPerm t) F) γ := by
  obtain ⟨u,w,hn,ht,ho,hs⟩ := ha
  refine ⟨u,w,hn,ht,?_,?_⟩
  · intro s hu hw
    obtain ⟨y,rfl⟩ := F.surjective s
    rw [he] at hu hw
    change F.permCongr _ (F y) = _
    rw [permCongr_apply,symm_apply_apply,ho y hu hw]
  · intro s
    obtain ⟨y,rfl⟩ := F.surjective s
    change F.permCongr _ (F.permCongr _ (F y)) = _
    rw [permCongr_apply,permCongr_apply,symm_apply_apply,symm_apply_apply,hs]

omit [DecidableEq L] in
theorem Single.relabel {D : Tower p q π}
    {e : L ≃ Fiber p q V t} {γ : FundamentalGroup (Base V) t} (ha : Single D e γ)
    (F : ↥(π ⁻¹' {t}) ≃ S) (tag : S → L) (he : ∀ y, tag (F y) = e.symm (D.block y)) :
    Only tag (action (D.cov.monodromyPerm t) F) γ := by
  obtain ⟨w,hw⟩ := ha
  refine ⟨w,?_⟩
  intro s hu
  obtain ⟨y,rfl⟩ := F.surjective s
  rw [he] at hu
  change F.permCongr _ (F y) = _
  rw [permCongr_apply,symm_apply_apply,hw y hu]

def powerTower (g : Regular (power p N) (power q N) V k) :
    Tower p q (projection (power p N) (power q N) V) :=
  ⟨g.covering,raise N,raise_continuous,raise_projection⟩

def pairTower (hw : Over f V W) (g : IsCoveringMap (hw.project N)) :
    Tower f 1 (hw.project N) :=
  ⟨g,hw.middle ∘ projection (pairP N) (pairQ N) W,hw.middle.continuous.comp
    ((((pairP N).continuous.comp continuous_subtype_val).div
      ((pairQ N).continuous.comp continuous_subtype_val) fun z => z.property.1).subtype_mk _),
    fun _ => rfl⟩

def Near (v : ↥V) (P : FundamentalGroup (Base V) t → Prop) :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ b : Based t v, b.radius.r < δ → P b.cls

theorem power_swap (h : Regular p q V d) (g : Regular (power p N) (power q N) V k)
    (hN : 0 < N) (hz : AvoidZero p q V) (e : L ≃ Fiber p q V t)
    (hb : Branch p q d v.val) (ha : ∀ x, (p - C v.val * q).eval x = 0 → x ≠ 0) :
    Near v (Swap h e (fun s => s.val.1) (powerAction g e)) := by
  obtain ⟨δ,hδ,hh⟩ := hb.crossing h (powerTower g) e (fun a h => power_ordinary hN hz (ha a h))
  exact ⟨δ,hδ,fun b h => (hh b h).relabel (powerSheets N e) _ (fun _ => rfl)⟩

omit [DecidableEq L] in
theorem power_single (h : Regular p q V d) (g : Regular (power p N) (power q N) V k)
    (hN : 0 < N) (hz : AvoidZero p q V) (e : L ≃ Fiber p q V t)
    (hb : Unbranched p q d v.val) (ha : (p - C v.val * q).eval 0 = 0) :
    Near v (Only (fun s => s.val.1) (powerAction g e)) := by
  obtain ⟨δ,hδ,hh⟩ := hb.single h (powerTower g) e 0 ha (fun _ _ => power_ordinary hN hz)
  exact ⟨δ,hδ,fun b h => (hh b h).1.relabel (powerSheets N e) _ (fun _ => rfl)⟩

theorem pair_swap (h : Regular f 1 V d) (hw : Over f V W)
    (hp : f.eval 2 ∈ V) (hm : f.eval (-2) ∈ V) (g : IsCoveringMap (hw.project N))
    (hN : 0 < N) (e : L ≃ Fiber f 1 V t)
    (hb : Branch f 1 d v.val) (ha : v.val ≠ f.eval 2) (ha' : v.val ≠ f.eval (-2)) :
    Near v (Swap h e (fun s => s.val.1) (pairedAction hw hN g e)) := by
  have hc (a : ℂ) (he : (f - C v.val * 1).eval a = 0) :
      OrdinaryAt (fun z => ((pairTower hw g).r z).val) a := by
    rw [mul_one,eval_sub,eval_C,sub_eq_zero] at he
    exact pair_ordinary hw hp hm hN (fun hh => ha (he.symm.trans (congrArg f.eval hh)))
      (fun hh => ha' (he.symm.trans (congrArg f.eval hh)))
  obtain ⟨δ,hδ,hh⟩ := hb.crossing h (pairTower hw g) e hc
  exact ⟨δ,hδ,fun b h => (hh b h).relabel (hw.pairSheets N hN e) _ (fun _ => rfl)⟩

omit [DecidableEq L] in
theorem pair_single (h : Regular f 1 V d) (hw : Over f V W)
    (hp : f.eval 2 ∈ V) (hm : f.eval (-2) ∈ V) (g : IsCoveringMap (hw.project N))
    (hN : 0 < N) (e : L ≃ Fiber f 1 V t)
    (hb : Unbranched f 1 d v.val) (a : ℂ) (ha : f.eval a = v.val)
    (h2 : f.eval 2 ≠ f.eval (-2)) (hs : a = 2 ∨ a = -2) :
    Near v (Only (fun s => s.val.1) (pairedAction hw hN g e)) := by
  have hc (x : ℂ) (he : (f - C v.val * 1).eval x = 0) (hn : x ≠ a) :
      OrdinaryAt (fun z => ((pairTower hw g).r z).val) x := by
    rw [mul_one,eval_sub,eval_C,sub_eq_zero] at he
    have he' := he.trans ha.symm
    rcases hs with rfl|rfl
    · exact pair_ordinary hw hp hm hN hn (fun h => h2 (he'.symm.trans (congrArg f.eval h)))
    · exact pair_ordinary hw hp hm hN (fun h => h2 ((congrArg f.eval h).symm.trans he')) hn
  obtain ⟨δ,hδ,hh⟩ := hb.single h (pairTower hw g) e a (by simp [ha]) hc
  exact ⟨δ,hδ,fun b h => (hh b h).1.relabel (hw.pairSheets N hN e) _ (fun _ => rfl)⟩

end RPH.LocalPermutation
