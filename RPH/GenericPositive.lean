module

public import RPH.GenericLinear
public import RPH.GenericJet

@[expose] public section


/-! Exchange on an image of a finite box, followed by the first lower
layer of the missing row. The field and the free coordinates are fixed
before the choice of a relation. -/
noncomputable section
open NumberField Height Filter Module RPH.Projection RPH.Moving RPH.GenericBasis
open RPH.GenericWeights RPH.GenericJet RPH.GenericLinear
open scoped Classical Topology
namespace RPH.GenericPositive
variable {k p l c d : ℕ} {K A E V : Type}
    [Field K] [NumberField K] {a : ℕ → Fin k → ℝ} (f : LocalFrame a K)
    [Field E] [CharZero E] [Algebra K E] [AddCommGroup V] [Module E V]
    [Fintype A] {S : Finset (FinitePlace K)}

theorem represents_all (w : Moving.Place S) :
    ∃ v : RPH.Place K, absolute w = placeOf f v := by
  cases w with
  | inl w =>
    let : IsGalois ℚ K := f.galois
    obtain ⟨τ,h⟩ := ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := ℚ)
      f.incl.toRingHom (InfinitePlace.embedding w) (Subsingleton.elim _ _)
    refine ⟨.inl τ.symm,?_⟩
    ext x
    change w x = ‖(f.incl.toRingHom.comp τ.symm.toRingEquiv.toRingHom) x‖
    rw [← InfinitePlace.norm_embedding_eq w,← h]
    rfl
  | inr w =>
    refine ⟨.inr w.val.maximalIdeal,?_⟩
    change w.val.val = (FinitePlace.mk w.val.maximalIdeal).val
    rw [FinitePlace.mk_maximalIdeal]

theorem represents_growth (hs : ∀ v ∉ S, ∀ i ∈ f.support, v.val (f.value i) = 1)
    (e : ↥f.support) (v : RPH.Place K) (hg : grows f.incl v (f.value e)) :
    ∃ w : Moving.Place S, absolute w = placeOf f v := by
  cases v with
  | inl σ => exact ⟨.inl (InfinitePlace.mk (f.incl.toRingHom.comp σ.toRingEquiv.toRingHom)),rfl⟩
  | inr p =>
    have hv : FinitePlace.mk p ∈ S := by
      by_contra hn
      exact (positive_growth f hg).ne (hs (FinitePlace.mk p) hn e e.property).symm
    exact ⟨.inr ⟨_,hv⟩,rfl⟩

theorem growth_step {w : Moving.Place S} {v : RPH.Place K}
    (hw : absolute w = placeOf f v) (i e : Fin f.s → ℤ) (hg : grows f.incl v (f.value e)) :
    localLog w (f.value i) < localLog w (f.value (i+e)) := by
  have hu : f.value (i+e) = f.value i * f.value e := by
    rw [LocalFrame.value,ofAdd_add,map_mul]
    rfl
  have hp : 0 < weight w := by
    cases w with
    | inl z => change 0 < (z.mult:ℝ); exact_mod_cast InfinitePlace.mult_pos (w := z)
    | inr => exact zero_lt_one
  rw [hu,localLog_mul _ (value_ne f _) (value_ne f _)]
  refine lt_add_of_pos_right _ (div_pos (mul_pos hp (Real.log_pos ?_)) ?_)
  · rw [hw]
    exact positive_growth f hg
  · exact_mod_cast finrank_pos

theorem places (u : A → Fin f.s → ℤ) :
    ∃ S : Finset (FinitePlace K), (∀ v ∉ S, ∀ i ∈ f.support, v.val (f.value i) = 1) ∧
      (∀ v ∉ S, ∀ i, v.val (f.value (u i)) = 1) := by
  obtain ⟨S,hS⟩ := units_off_finite (x := fun j : ↥f.support ⊕ A =>
    f.value (j.elim Subtype.val u)) (fun _ => value_ne f _)
  exact ⟨S,fun v hv i hi => hS v hv (.inl ⟨i,hi⟩),fun v hv i => hS v hv (.inr i)⟩

theorem impossible (B : Split (f.W c) p l)
    (u : A → Fin f.s → ℤ) (I : A → Fin l → ℕ)
    (hi : Function.Injective (fun i => (u i,I i)))
    (hd : 0 < d) (x : A → V) (P : Selection E (size ∘ I) x d)
    (hbox : ∀ i, size (I i) = d → ∀ D, size D + 1 = d →
      ∀ e : ↥f.support, ∃ j, I j = D ∧ u j = u i + e.val)
    (hs : ∀ v ∉ S, ∀ i ∈ f.support, v.val (f.value i) = 1)
    (hx : ∀ v ∉ S, ∀ i, v.val (f.value (u i)) = 1)
    (y : Moving.Place S → A → V)
    (ht : ∀ w v, absolute w = placeOf f v →
      Translation u I (free_chart f E B v) x (y w))
    (L : Moving.Place S → V → ℕ → ℝ)
    (hl : MovingLower E L ↥P.kept)
    (hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ w i,
      L w (y w i) n ≤ localLog w (f.value (u i)) + ε) : False := by
  have ht' (w) : Triangular E (size ∘ I) x (y w) := by
    obtain ⟨v,hv⟩ := represents_all f w
    exact triangular u I (ht w v hv)
  let ω := fun (w : Moving.Place S) i => localLog w (f.value (u i))
  have hp (i) : ∑ w, ω w i = 0 := product_formula (value_ne f _) (fun v hv => hx v hv i)
  have hs' (j : ↥P.kept) (hj : size (I j) = d)
      (hn : P.basis.repr (x P.missing) j ≠ 0) : u j = u P.missing := by
    have he := top_weight_eq P ht' L ω hl hu hp j hj hn
    exact character_eq f (fun v hv => hx v hv j) (fun v hv => hx v hv P.missing)
      (fun w => (he w).le)
  obtain ⟨D,hD,hn⟩ := gradient_nonzero P hi hs' hd
  choose j hj he using hbox _ (missing_degree P) D hD
  let t (e : ↥f.support) : ↥P.kept :=
    ⟨j e,P.low (j e) (show size (I (j e)) < d by rw [hj e];omega)⟩
  apply hn
  apply gradient_zero (free_chart f E B) (fun v e => grows f.incl v (f.value e))
    (free_span f E B) _ (fun e => P.basis.repr (x P.missing) (t e))
  intro e v hg
  obtain ⟨w,hw⟩ := represents_growth f hs e v hg
  have hlt : ω w P.missing < ω w (t e) := by
    change localLog w (f.value (u P.missing)) < localLog w (f.value (u (j e)))
    rw [he e]
    exact growth_step f hw _ _ hg
  have hk : (size ∘ I) (t e).val + 1 = d := by
    change size (I (j e)) + 1 = d
    rw [hj e,hD]
  exact next_gradient P hs' (ht w v hw) hD e (t e) (hj e) (he e)
    (next_zero P ht' L ω hl hu hp (t e) hk w hlt)


/-- All dimensions, including a one-row image, are handled by moving_partial.
This form keeps the arithmetic inputs on the actual image. -/
theorem impossible_moving [Module K V] [IsScalarTower K E V]
    (st : FixedST K) (B : Split (f.W c) p l)
    (u : A → Fin f.s → ℤ) (I : A → Fin l → ℕ)
    (hi : Function.Injective (fun i => (u i,I i)))
    (hd : 0 < d) (x : A → V) (P : Selection E (size ∘ I) x d)
    (hbox : ∀ i, size (I i) = d → ∀ D, size D + 1 = d →
      ∀ e : ↥f.support, ∃ j, I j = D ∧ u j = u i + e.val)
    (hs : ∀ v ∉ S, ∀ i ∈ f.support, v.val (f.value i) = 1)
    (hx : ∀ v ∉ S, ∀ i, v.val (f.value (u i)) = 1)
    (y : Moving.Place S → A → V)
    (ht : ∀ w v, absolute w = placeOf f v →
      Translation u I (free_chart f E B v) x (y w))
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (ev : ℕ → V → K) (q : E → ℕ → K)
    (hdom : PartialLinear K ev)
    (hev : ∀ w, w ≠ 0 → ∀ᶠ n in atTop, ev n w ≠ 0)
    (hmul : ∀ a w, ∀ᶠ n in atTop, ev n (a • w) = q a n * ev n w)
    (hsmall : ∀ a, Sublinear m (fun n => logHeight₁ (q a n)))
    (hout : Sublinear m (fun n => outsidePlus S (fun i : ↥P.kept => ev n (x i))))
    {C : ℝ} (hC : 0 < C)
    (hh : ∀ᶠ n : ℕ in atTop, ∀ i : ↥P.kept, logHeight₁ (ev n (x i)) / (m n:ℝ) ≤ C)
    (hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ w i,
      localLog w (ev n (y w i)) / (m n:ℝ) ≤ localLog w (f.value (u i)) + ε) : False := by
  have hpos : Nonempty ↥P.kept := by
    have ht : size (I P.missing) = d := missing_degree P
    obtain ⟨i,D,_,he⟩ := predecessor (ht.symm ▸ hd : 0 < size (I P.missing))
    have hD := (size_add D i).symm.trans ((congrArg size he.symm).trans ht)
    by_cases hs' : f.support.Nonempty
    · obtain ⟨e,he⟩ := hs'
      obtain ⟨j,hj,_⟩ := hbox _ ht D hD ⟨e,he⟩
      exact ⟨⟨j,P.low _ (show size (I j) < d by rw [hj]; omega)⟩⟩
    · have h := free_span f E B
      have he' : (Pi.single i 1 : Fin l → E) ∈ (⊥ : Submodule E (Fin l → E)) := by
        have h0 : Submodule.span E {z | ∃ (u : ↥f.support) (v w : RPH.Place K),
            grows f.incl v (f.value u) ∧ grows f.incl w (f.value u) ∧
            z = free_chart f E B v u - free_chart f E B w u} ≤ ⊥ := by
          rw [Submodule.span_le]
          rintro _ ⟨u,_⟩
          exact (hs' ⟨u,u.property⟩).elim
        rw [h] at h0
        exact h0 Submodule.mem_top
      rw [Submodule.mem_bot] at he'
      have hh' := congrFun he' i
      simp at hh'
  let L : Moving.Place S → V → ℕ → ℝ :=
    fun w t n => localLog w (ev n t) / (m n:ℝ)
  have hl : MovingLower E L ↥P.kept := by
    apply moving_partial st S hm P.basis ev q hdom hev hmul hsmall _ hC
    · simpa only [P.row] using hh
    · simpa only [P.row] using hout
  exact impossible f B u I hi hd x P hbox hs hx y ht L hl hu

end RPH.GenericPositive
