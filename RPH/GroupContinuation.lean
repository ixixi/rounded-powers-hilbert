module

public import RPH.GroupCoset

@[expose] public section


/-! Permutations obtained by continuous motion of a complete list
of distinct roots are induced by a single generic automorphism. -/
noncomputable section
open Polynomial Equiv RPH.Ordering RPH.Joint
open scoped Classical
namespace RPH.GroupComparison
variable {J S : Type} [Fintype J] [TopologicalSpace S] [PreconnectedSpace S]
  {P : J → ℂ[X][X]}

theorem orbit_at (h : ∀ i, (P i).Monic) {t : ℂ}
    (hs : ∀ i, ((P i).map (evalRingHom t)).Separable)
    (y : ∀ i, RootSpace (genericLine (P i)) → ℂ) (hi : ∀ i, Function.Injective (y i))
    (hr : ∀ i z, ((P i).map (evalRingHom t)).eval (y i z) = 0) :
    ∃ p : Actions P, ∀ q : Actions P, test (entries h) (evalRingHom t) (values y q) ↔
      ∃ σ, q = p * blocks (fun i => genericLine (P i)) σ := by
  obtain ⟨φ,hφ⟩ := evaluate t
  choose e he using fun i => specialized_equiv hφ (h i) (hs i)
  let g (i : J) (z : RootSpace (genericLine (P i))) :
      ((P i).map (evalRingHom t)).rootSet ℂ :=
    ⟨y i z,(mem_rootSet_of_ne (hs i).ne_zero).mpr (hr i z)⟩
  have hb (i) : Function.Bijective (g i) := (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fun _ _ hz => hi i (congrArg Subtype.val hz),Fintype.card_congr (e i)⟩
  let r (i) := Equiv.ofBijective (g i) (hb i)
  let p : Actions P := fun i => (e i).trans (r i).symm
  refine ⟨p,coset h hφ y hi p (fun i z => ?_)⟩
  exact (congrArg Subtype.val ((r i).apply_symm_apply (e i z))).trans (he i z)

theorem continuation (h : ∀ i, (P i).Monic) (x : S → ℂ) (hx : Continuous x)
    (hs : ∀ s i, ((P i).map (evalRingHom (x s))).Separable)
    (y : S → ∀ i, RootSpace (genericLine (P i)) → ℂ)
    (hy : ∀ i z, Continuous fun s => y s i z) (hi : ∀ s i, Function.Injective (y s i))
    (hr : ∀ s i z, ((P i).map (evalRingHom (x s))).eval (y s i z) = 0)
    {a b : S} (he : x b = x a) {φ : A →+* ℂ}
    (hφ : φ.comp (algebraMap ℂ[X] A) = evalRingHom (x a))
    (ha : ∀ i z, y a i z = φ (integralRoot (h i) z))
    (q : Actions P) (hb : ∀ i z, y b i z = y a i (q i z)) :
    ∃ σ : Absolute T, blocks (fun i => genericLine (P i)) σ = q := by
  let U (s : S) (g : Actions P) := test (entries h) (evalRingHom (x s)) (values (y s) g)
  have hc (g) : IsClosed {s | U s g} :=
    closed_test _ x hx (fun s => values (y s) g) fun i => hy _ _
  have hc' := coset h hφ (y a) (hi a) 1 ha
  have ha' : U a 1 := (hc' _).mpr ⟨1,by rw [map_one,mul_one]⟩
  have ht := constant_coset (blocks (fun i => genericLine (P i))) U hc
    (fun s => orbit_at h (hs s) _ (hi s) (hr s)) ha' b
  change test (entries h) (evalRingHom (x b)) (values (y b) 1) at ht
  rw [he,show values (y b) 1 = values (y a) q from funext fun j => hb j.1 j.2] at ht
  obtain ⟨σ,hσ⟩ := (hc' _).mp ht
  exact ⟨σ,(hσ.trans (one_mul _)).symm⟩

end RPH.GroupComparison
