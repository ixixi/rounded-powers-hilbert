module

public import RPH.OrderedFamilyLabels

@[expose] public section


/-! Transitivity from actual complex loops on the fibres of the three
finite étale algebras, with the coefficient map held fixed at the base point. -/
noncomputable section
open Polynomial
namespace RPH.Ordered.Family
open RationalCover (Base Regular values freePoints prodPoints pairPoints freeLine productLine
  pairLine Over)
open LabelTransport (powerAction pairedAction)
variable {s N : ℕ} {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
  {P : R[X]} {ρ : Rˣ} {φ : R →+* ℂ} {x : Fin s → A} {F : Rule R s}
  {p q : ℂ[X]} {V : Finset ℂ} {t : Base V}

theorem LinePoint.ordinary (h : Regular p 1 V s) (hm : P.Monic) (he : P.map φ = p - C t.val) :
    LinePoint P s φ p 1 t := by
  rw [← mul_one (C t.val)] at he
  exact ⟨h,hm.map _,by rw [he,h.degree],by rw [he]; exact h.separable t,
    fun _ => by rw [he]⟩

theorem LinePoint.linear (h : Regular (-p) X V s) (hm : P.Monic) (hs : P.Separable)
    (he : P.map φ = p + C t.val * X) : LinePoint P s φ (-p) X t := by
  have e : -p - C t.val * X = -(P.map φ) := by rw [he,neg_add']
  exact ⟨h,hm.map _,by simpa only [e,natDegree_neg] using h.degree t,hs.map,
    fun _ => by rw [e,eval_neg,neg_eq_zero]⟩

theorem endpoints (u : ℂ → ℂ) (D : (Fin s → ℂ) → Prop)
    (e : Fiber A φ ≃ Labels p q t s u D) (he : ∀ f, (e f).val.1 = f.val ∘ x)
    (f g : Fiber A φ) :
    ∃ (j : Fin s ≃ RationalCover.Fiber p q V t) (τ : Equiv.Perm (Fin s)),
      D (f.val ∘ x) ∧ D (g.val ∘ x) ∧ (∀ i, u (f.val (x i)) = values j i) ∧
        (∀ i, u (g.val (x i)) = values j (τ i)) := by
  let j := (e f).val.2
  let k := (e g).val.2
  have point (a : Fiber A φ) (i) : u (a.val (x i)) = values (e a).val.2 i :=
    (congrArg u (congrFun (he a).symm i)).trans ((e a).property.2 i)
  refine ⟨j,k.trans j.symm,he f ▸ (e f).property.1,he g ▸ (e g).property.1,point f,fun i => ?_⟩
  rw [point g]
  change values k i = values j (j.symm (k i))
  simp [values]

theorem free_loop {t : Base (freePoints p)}
    (hd : 2 ≤ s) (hp : p.natDegree = s) (h : Critical.Free p) (hn : 0 < N)
    (hm : P.Monic) (he : P.map φ = p - C t.val) (hx : Models (Free P s N) x)
    (f g : Fiber A φ) :
    ∃ (r : Regular (RationalCover.power p N) (RationalCover.power 1 N) (freePoints p) (s*N))
      (j : Fin s ≃ RationalCover.Fiber p 1 (freePoints p) t) (τ : Equiv.Perm (Fin s))
      (hf : ∀ i, f.val (x i)^N = values j i) (hg : ∀ i, g.val (x i)^N = values j (τ i))
      (α : FundamentalGroup (Base (freePoints p)) t),
      ∀ i, powerAction r j α ⟨(i,f.val (x i)),hf i⟩ = ⟨(τ i,g.val (x i)),hg i⟩ := by
  have : Nonempty (Fin s) := ⟨⟨0,by omega⟩⟩
  obtain ⟨_,hr,_,r⟩ := freeLine hd hp h hn
  obtain ⟨e,he'⟩ := free_labels (LinePoint.ordinary hr hm he) hx
  obtain ⟨j,τ,_,_,hf,hg⟩ := endpoints _ _ e he' f g
  exact ⟨r,j,τ,hf,hg,LocalPermutation.free hd hp h hn r j 1 τ (f.val ∘ x) (g.val ∘ x) hf hg⟩

theorem product_loop {t : Base (prodPoints p)}
    (hd : 2 ≤ s) (hp : p.eval 0 ≠ 0) (h : Critical.Product s p) (hn : 0 < N)
    (hm : P.Monic) (hs : P.Separable) (he : P.map φ = p + C t.val * X)
    (hx : Models (Product P s N ρ) x) (f g : Fiber A φ) :
    ∃ (r : Regular (RationalCover.power (-p) N) (RationalCover.power X N) (prodPoints p) (s*N))
      (j : Fin s ≃ RationalCover.Fiber (-p) X (prodPoints p) t) (τ : Equiv.Perm (Fin s))
      (hf : ∀ i, f.val (x i)^N = values j i) (hg : ∀ i, g.val (x i)^N = values j (τ i))
      (α : FundamentalGroup (Base (prodPoints p)) t),
      ∀ i, powerAction r j α ⟨(i,f.val (x i)),hf i⟩ = ⟨(τ i,g.val (x i)),hg i⟩ := by
  have : Nonempty (Fin s) := ⟨⟨0,by omega⟩⟩
  obtain ⟨_,hr,r⟩ := productLine hd hp h hn
  obtain ⟨e,he'⟩ := product_labels (LinePoint.linear hr hm hs he) hx
  obtain ⟨j,τ,h1,h2,hf,hg⟩ := endpoints _ _ e he' f g
  exact ⟨r,j,τ,hf,hg,LocalPermutation.product hd hp h hn r j 1 τ
    (f.val ∘ x) (g.val ∘ x) hf hg (φ ρ.val) h1 h2⟩

theorem pair_loop {t : Base (pairPoints p)}
    (hd : 2 ≤ s) (hp : p.natDegree = s) (h : Critical.Pair p) (hn : 0 < N)
    (hm : P.Monic) (he : P.map φ = p - C t.val) (hx : Models (Pair P s N) x)
    (f g : Fiber A φ) :
    ∃ (W : Finset ℂ) (w : Over p (pairPoints p) W) (r : IsCoveringMap (w.project N))
      (j : Fin s ≃ RationalCover.Fiber p 1 (pairPoints p) t) (τ : Equiv.Perm (Fin s))
      (hf : ∀ i, f.val (x i) ≠ 0 ∧ f.val (x i)^N + (f.val (x i)^N)⁻¹ = values j i)
      (hg : ∀ i, g.val (x i) ≠ 0 ∧ g.val (x i)^N + (g.val (x i)^N)⁻¹ = values j (τ i))
      (α : FundamentalGroup (Base (pairPoints p)) t),
      ∀ i, pairedAction w hn r j α ⟨(i,f.val (x i)),hf i⟩ = ⟨(τ i,g.val (x i)),hg i⟩ := by
  have : Nonempty (Fin s) := ⟨⟨0,by omega⟩⟩
  obtain ⟨_,hr,hp',hm'⟩ := pairLine hd hp h
  obtain ⟨W,w⟩ := hr.exists_over (by omega)
  have r := w.covering hr hp' hm' hn
  obtain ⟨e,he'⟩ := pair_labels hn (LinePoint.ordinary hr hm he) hx
  obtain ⟨j,τ,h1,h2,hf,hg⟩ := endpoints _ _ e he' f g
  exact ⟨W,w,r,j,τ,fun i => ⟨h1 i,hf i⟩,fun i => ⟨h2 i,hg i⟩,
    LocalPermutation.paired hd hp h hn w r j 1 τ (f.val ∘ x) (g.val ∘ x)
      (fun i => ⟨h1 i,hf i⟩) (fun i => ⟨h2 i,hg i⟩)⟩

end RPH.Ordered.Family
