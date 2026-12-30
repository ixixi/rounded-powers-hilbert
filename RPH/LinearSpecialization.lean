module

public import RPH.FixedSpecialization
public import RPH.Linear

@[expose] public section


/-! Applications to rounded linear combinations. The initial values at
the poles of rational functions may be chosen arbitrarily. -/
noncomputable section
open Polynomial Filter RPH.Series RPH.Covers
namespace RPH.Specialization
variable {k l : ℕ} {K : Type} [Field K] {a : Fin k → ℝ}

theorem congr {z w : ℕ → Fin l → ℤ} (h : z =ᶠ[atTop] w) : UH K z ↔ UH K w := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  have sub {u v : ℕ → Fin l → ℤ} (he : ∀ n ≥ N, u n = v n) (hu : UH K u) : UH K v := by
    intro T ht
    apply ((hu T ht).union (Set.finite_Iio N)).subset
    intro m hm
    by_cases hm' : N ≤ m
    · left
      change coords K (u m) ∈ T
      rwa [he m hm']
    · exact Or.inr (lt_of_not_ge hm')
  exact ⟨sub hN,sub (fun n h => (hN n h).symm)⟩

theorem matrix (ha : ∀ i, 1 < a i) (halg : ∀ i, IsAlgebraic ℚ (a i))
    (hi : Function.Injective a) (hni : ∀ i, ¬ IsIntegral ℤ (a i)) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (f : Frame a L),
      Purity f.s → PoleBound f → EtaleSplits f.s →
      ∀ (A : Matrix (Fin l) (Fin k) ℚ) (w : ℕ → Fin l → ℤ), Linear.RoundedCombination A a w →
        (UH ℚ w ↔ A.rank = l) := by
  obtain ⟨L,_,_,f,_⟩ := Frame.exists_tuple a halg ha Nat.one_pos
  refine ⟨L,inferInstance,inferInstance,f,fun hp hb hs A w hw => ?_⟩
  have hu := (full f hp hb hs ha hi hni).2 _ (boundedRounding_floor a) ℚ
  exact uh_iff.trans (Linear.rounded_criterion A a w hw (uh_iff.mp hu))

theorem finite_poles {x : ℝ} (hx : 1 < x) (q : Fin l → Polynomial ℚ) (hq : ∀ i, q i ≠ 0) :
    ∀ᶠ m : ℕ in atTop, ∀ i, aeval (x^m) (q i) ≠ 0 := by
  apply eventually_all.mpr
  intro i
  let ι := algebraMap ℚ ℝ
  have h : (q i).map ι ≠ 0 := by
    intro h
    exact hq i ((map_injective ι ι.injective) (h.trans (Polynomial.map_zero _).symm))
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt hx).eventually
    (eventually_atTop_not_isRoot _ h)] with m hm
  simpa [IsRoot.def,eval_map,aeval_def,ι] using hm

theorem rational {x : ℝ} (hx : 1 < x) (ha : IsAlgebraic ℚ x) (hi : ¬ IsIntegral ℤ x)
    (s q : Fin l → Polynomial ℚ) (hq : ∀ i, q i ≠ 0) :
    ∃ (d : ℕ) (L : Type) (_ : Field L) (_ : NumberField L) (f : Frame (consecutive x d) L),
      Purity f.s → PoleBound f → EtaleSplits f.s →
      ∀ z : ℕ → Fin l → ℤ, (∀ m i, aeval (x^m) (q i) ≠ 0 →
        z m i = ⌊aeval (x^m) (s i) / aeval (x^m) (q i)⌋) →
      (UH ℚ z ↔ LinearIndependent ℚ (fun i : Option (Fin l) =>
        i.elim (1 : Polynomial ℚ) (fun j => s j / q j))) := by
  let d := Finset.univ.sup fun i => (s i / q i).natDegree
  obtain ⟨L,_,_,f,_⟩ := Frame.exists_consecutive hx ha d
  refine ⟨d,L,inferInstance,inferInstance,f,fun hp hb hs z hz => ?_⟩
  have hu := (full f hp hb hs (fun i => one_lt_pow₀ hx (Nat.succ_ne_zero _))
    (fun i j h => Fin.ext (Nat.succ.inj ((pow_right_strictMono₀ hx).injective h)))
    (fun i h => hi (IsIntegral.of_pow (Nat.succ_pos i.val) h))).2 _ (boundedRounding_floor _) ℚ
  refine Iff.trans (congr ?_) (uh_iff.trans (Linear.rational_floor_criterion hx s q hq
    (fun i => Finset.le_sup (f := fun j => (s j / q j).natDegree) (Finset.mem_univ i))
    (uh_iff.mp hu)))
  filter_upwards [finite_poles hx q hq] with m hm
  exact funext fun i => hz m i (hm i)

end RPH.Specialization
