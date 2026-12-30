module

public import RPH.Diagonal
public import Mathlib.Tactic.Ring

@[expose] public section


/-! One-row exchange, equality at the top degree, and the zero-weight test. -/
noncomputable section
open Filter Module
namespace RPH
variable {ι ν : Type} [Fintype ι] [Fintype ν] {K V : Type} [Field K]
    [AddCommGroup V] [Module K V]

/-- A row of nonzero coefficient can be used as a pivot in the image space. -/
theorem exchange_independent [DecidableEq ι] (b : Basis ι K V)
    (r : V) (i : ι) (h : b.repr r i ≠ 0) :
    LinearIndependent K (Function.update (⇑b) i r) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hp := congrArg (b.coord i) hg
  rw [map_sum, map_zero, Finset.sum_eq_single i] at hp
  · rw [map_smul, smul_eq_mul, Function.update_self, Basis.coord_apply] at hp
    have hi := (mul_eq_zero.mp hp).resolve_right h
    apply (Fintype.linearIndependent_iff.mp b.linearIndependent g)
    rw [← hg]
    refine Finset.sum_congr rfl ?_
    intro j _
    by_cases hji : j = i
    · simp [hji, hi]
    · rw [Function.update_of_ne hji]
  · intro j _ hji
    simp [Basis.coord_apply, Basis.repr_self,
      hji, Ne.symm hji]
  · simp

/-- Normalized lower bound required of the evaluations of independent rows.
The application obtains this from the moving subspace bound. -/
def MovingLower (K : Type) [Field K] [Module K V] (L : ν → V → ℕ → ℝ) (ι : Type)
    [Fintype ι] : Prop :=
  ∀ rows : ν → ι → V, (∀ v, LinearIndependent K (rows v)) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      -ε ≤ ∑ v, ∑ j, L v (rows v j) n

theorem exchange_weight [DecidableEq ι] [DecidableEq ν] (b : ν → Basis ι K V)
    (r : ν → V) (L : ν → V → ℕ → ℝ) (w : ν → ι → ℝ) (w₀ : ν → ℝ)
    (hlower : MovingLower K L ι)
    (hupper : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ v i,
      L v (b v i) n ≤ w v i + ε ∧ L v (r v) n ≤ w₀ v + ε)
    (hprod : ∀ i, ∑ v, w v i = 0)
    (v : ν) (i : ι) (hpivot : (b v).repr (r v) i ≠ 0) :
    w v i ≤ w₀ v := by
  let rows : ν → ι → V := fun u =>
    if u = v then Function.update (⇑(b v)) i (r v) else ⇑(b u)
  have hind (u) : LinearIndependent K (rows u) := by
    by_cases h : u = v
    · subst u
      simpa [rows] using exchange_independent (b v) (r v) i hpivot
    · simpa [rows,h] using (b u).linearIndependent
  by_contra! hlt
  let M : ℝ := (Fintype.card ν : ℝ) * (Fintype.card ι : ℝ)
  have hm : 0 ≤ M := by unfold M; positivity
  let ε := (w v i - w₀ v) / (M+2)
  have hε : 0 < ε := div_pos (sub_pos.mpr hlt) (by positivity)
  obtain ⟨n,hn,hu⟩ := ((hlower rows hind ε hε).and (hupper ε hε)).exists
  have hle (u : ν) (j : ι) : L u (rows u j) n ≤
      w u j + ε + if u = v then (if j = i then w₀ v - w v i else 0) else 0 := by
    by_cases h : u = v
    · subst u
      by_cases h' : j = i
      · subst j
        simp only [rows, ite_true, Function.update_self]
        linarith [(hu v i).2]
      · simpa [rows,h', Function.update_of_ne h'] using (hu v j).1
    · simpa [rows,h] using (hu u j).1
  have hs := hn.trans (Finset.sum_le_sum (fun u _ =>
    Finset.sum_le_sum (fun j _ => hle u j)))
  have hs₀ : ∑ u, ∑ j, w u j = 0 := by rw [Finset.sum_comm]; simp [hprod]
  have hdelta : (∑ u : ν, ∑ j : ι,
      if u = v then (if j = i then w₀ v - w v i else 0) else 0) = w₀ v - w v i := by
    simp
  simp only [Finset.sum_add_distrib, hs₀, hdelta, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← mul_assoc] at hs
  have hc : ε * (M+2) = w v i - w₀ v :=
    div_mul_cancel₀ _ (by positivity)
  change -ε ≤ 0 + M * ε + (w₀ v - w v i) at hs
  linarith

theorem balanced_eq {x y : ν → ℝ} (h : ∀ v, x v ≤ y v)
    (hx : ∑ v, x v = 0) (hy : ∑ v, y v = 0) : x = y :=
  funext fun v => (Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
    (fun v _ => h v)).mp (hx.trans hy.symm) v (Finset.mem_univ _)

/-- Kronecker via the finiteness of points of bounded height. -/
theorem torsion_of_places [NumberField K] {x : K} (hx : x ≠ 0)
    (hinf : ∀ v : NumberField.InfinitePlace K, v x = 1)
    (hfin : ∀ v : NumberField.FinitePlace K, v x = 1) :
    ∃ n : ℕ, 0 < n ∧ x ^ n = 1 := by
  have hh : Height.logHeight₁ x = 0 := by
    rw [NumberField.logHeight₁_eq]
    simp [hinf, hfin]
  have hf : {y : K | Height.logHeight₁ y ≤ 0}.Finite :=
    NumberField.finite_setOfPred_logHeight₁_le K 0
  have hm : Set.MapsTo (fun n : ℕ => x ^ n) Set.univ {y : K | Height.logHeight₁ y ≤ 0} := by
    intro n _
    simp [Height.logHeight₁_pow, hh]
  obtain ⟨i,_,j,_,hne,he⟩ := Set.infinite_univ.exists_ne_map_eq_of_mapsTo hm hf
  have step (i j : ℕ) (h : i < j) (he : x ^ i = x ^ j) :
      ∃ n : ℕ, 0 < n ∧ x ^ n = 1 := by
    refine ⟨j-i, Nat.sub_pos_of_lt h, ?_⟩
    apply mul_left_cancel₀ (pow_ne_zero i hx)
    rw [← pow_add, Nat.add_sub_of_le h.le, mul_one, he]
  rcases lt_or_gt_of_ne hne with h | h
  · exact step i j h he
  · exact step j i h he.symm

/-- Equality of local values determines a free character. -/
theorem character_eq_of_places {A : Type} [NumberField K] (g : A → K)
    (gnz : ∀ i, g i ≠ 0)
    (gfree : ∀ i j n, 0 < n → (g i / g j) ^ (n : ℕ) = 1 → i = j)
    {i j : A} (hv : ∀ v : NumberField.InfinitePlace K, v (g i) = v (g j))
    (hw : ∀ v : NumberField.FinitePlace K, v (g i) = v (g j)) : i = j := by
  apply torsion_of_places (div_ne_zero (gnz i) (gnz j)) ?_ ?_ |>.elim
  · exact fun n h => gfree i j n h.1 h.2
  · intro v
    rw [map_div₀, hv v, div_self (by simpa using gnz j)]
  · intro v
    rw [map_div₀, hw v, div_self (by simpa using gnz j)]

omit [Fintype ν] in
/-- The degree-(d-1) coefficient identities on two growing charts force
the gradient functional to vanish on the entire space of differences. -/
theorem gradient_zero {A : Type} (p : ν → A → V) (grows : ν → A → Prop)
    (hc : Submodule.span K {x | ∃ u v w, grows v u ∧ grows w u ∧ x = p v u - p w u} = ⊤)
    (grad : V →ₗ[K] K) (lower : A → K)
    (h : ∀ u v, grows v u → lower u + grad (p v u) = 0) : grad = 0 := by
  apply LinearMap.ker_eq_top.mp
  rw [← top_le_iff, ← hc, Submodule.span_le]
  rintro x ⟨u,v,w,hv,hw,rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, sub_eq_zero]
  exact add_left_cancel ((h u v hv).trans (h u w hw).symm)

end RPH
