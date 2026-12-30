module

public import RPH.OrderedTransfer

@[expose] public section


/-! The two pencils with moving constant coefficient. A root is
identified with minus the value of a power or a reciprocal sum. -/
noncomputable section
open Polynomial Finset Equiv
open scoped Classical unitInterval
namespace RPH.Ordered
open FreeClosure Critical Groups
variable {s d N : ℕ} {K : Type} [Field K] [Algebra ℂ K]

def project {R : Type} [CommRing R] (pair : Bool) (N : ℕ) (a : Rˣ) : R :=
  if pair then side N a else ↑(a ^ N)

def value (pair : Bool) (N : ℕ) (a : ℂ) : ℂ :=
  if pair then a ^ N + (a ^ N)⁻¹ else a ^ N

theorem value_scaled (e : K ≃+* ℂ) (l : ℂˣ) (hl : l ^ N = -1) (b : Bool)
    (f : A s →ₐ[ℂ] K) (x : (A s)ˣ) :
    value b N (scale e l (push f x)) = -e (f (project b N x)) := by
  cases b
  · unfold value project
    simp only [Bool.false_eq_true, ↓reduceIte,scale_power e l hl,← push_val,map_pow]
  · simpa only [value,project,↓reduceIte,side_map] using scale_side e l hl (push f x)

theorem path_ordinary (b : Bool) (hd : 2 ≤ s+1) (hn : 0 < N)
    (v : Fin (s+1) → K) (hi : AlgebraicIndependent ℂ v) (e : K ≃+* ℂ)
    (x : Fin (s+1) → ℂ) (he : monicFamily (e ∘ v) = ∏ i, (X - C (x i)))
    (π : Perm (Fin (s+1))) (a z : Fin (s+1) → ℂ)
    (ha : ∀ i, a i ≠ 0 ∧ value b N (a i) = x i)
    (hz : ∀ i, z i ≠ 0 ∧ value b N (z i) = x (π i)) :
    ∃ y : I → Fin (s+1) → ℂ, (∀ i, Continuous fun u => y u i) ∧ y 0 = a ∧ y 1 = z ∧
      (∀ u i, y u i ≠ 0) ∧ ∀ u, ∃ r,
      ∏ i, (X - C (value b N (y u i))) = form (s+1) (e ∘ v ∘ Fin.castSucc) - C r := by
  obtain ⟨hs,h₀,h₁,h₂⟩ := ordinary_points e v hi
  rw [split_constant] at hs h₀ h₁ h₂ he
  obtain ⟨hg,hp⟩ := ordinary_guard e hd _ (hi.comp Fin.castSucc (Fin.castSucc_injective _))
  cases b
  · exact free_line hd hn (Fintype.card_fin _) _ hg _ hs h₀ _ he π a z
      (fun i => (ha i).2) (fun i => (hz i).2)
  · exact pair_line hd hn (Fintype.card_fin _) _ hp _ hs h₁ h₂ _ he π a z ha hz


theorem ordinary_transfer (b : Bool) (hd : d ≤ s) (hs : 2 ≤ s+1) (hn : 0 < N)
    (v : Fin (s+1) → A (s+1)) (hv : v = project b N ∘ Y)
    (p : A (s+1)) (hp : Over (topE d v) p)
    (e : K ≃+* ℂ) (f g : A (s+1) →ₐ[ℂ] K)
    (hi : AlgebraicIndependent ℂ (f ∘ topE (s+1) v))
    (π : Perm (Fin (s+1))) (h : ∀ i, f (v i) = g (v (π i))) :
    f p = g p := by
  obtain ⟨l,hl⟩ := unit_root hn (-1)
  let a := scale e l ∘ push f ∘ (@Y (s+1))
  let z := scale e l ∘ push g ∘ (@Y (s+1))
  let x (i : Fin (s+1)) := -e (f (v i))
  have ha (i) : a i ≠ 0 ∧ value b N (a i) = x i :=
    ⟨scale_ne e l _,by unfold x; rw [hv]; exact value_scaled e l hl b f (Y i)⟩
  have hz (i) : z i ≠ 0 ∧ value b N (z i) = x (π.symm i) := by
    refine ⟨scale_ne e l _,?_⟩
    unfold x
    rw [h,apply_symm_apply,hv]
    exact value_scaled e l hl b g (Y i)
  rw [topE_map] at hi
  obtain ⟨y,hy,h₀,h₁,hne,hr⟩ := path_ordinary b hs hn _ hi e x
    (vieta e (f ∘ v) (Fintype.card_fin _)) π.symm a z ha hz
  let F := follow e l y hne id
  have hit : AlgebraicIndependent ℂ (f ∘ topE d v) := by
    rw [topE_map]
    exact hi.comp (Fin.castLE (show d ≤ s+1 by omega)) (Fin.castLE_injective _)
  refine transfer e v p hp f g hit hd F
    (endpoint _ _ _ _ id _ f Y (fun _ => rfl) h₀)
    (endpoint _ _ _ _ id _ g Y (fun _ => rfl) h₁)
    (along _ _ _ _ id hy) (e ∘ topE s (f ∘ v)) ?_
  intro u
  obtain ⟨r,hr⟩ := hr u
  refine ordinary_prefix e _ (Fintype.card_fin _) _ r (Eq.trans ?_ hr)
  apply prod_congr rfl
  intro i _
  have hval : scale e l (push (F u) (Y i)) = y u i := by
    rw [show F u = follow e l y hne id u from rfl,follow,atUnits_Y]
    exact scale_unscale e l _ _
  rw [Function.comp_apply,hv,Function.comp_apply,← value_scaled e l hl b (F u),hval]

end RPH.Ordered
