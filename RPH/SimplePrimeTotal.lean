module

public import RPH.SimplePrimeEval
public import RPH.SimplePrimeFixed

@[expose] public section


/-! Sum the local slopes to account for every excluded place, including
the finite places where the leading characters are not units. -/
noncomputable section
open RPH.Laurent RPH.GenericIndependence
open NumberField Filter RPH.Projection RPH.Moving RPH.Parameters RPH.GenericGerms
open RPH.GenericLaurent RPH.GenericObservations RPH.Series RPH.Weighted
open scoped Classical Topology

namespace RPH.SimplePrime
variable {K : Type} [Field K] [NumberField K] {k p l c : ℕ} {a : ℕ → Fin k → ℝ}
    {f : LocalFrame a K}

theorem above_superset (U : Finset (FinitePlace K)) : ∃ T, U ⊆ above K T := by
  refine ⟨U.biUnion (fun v => v.maximalIdeal.asIdeal.absNorm.primeFactors),?_⟩
  intro v hv
  let w := v.maximalIdeal
  let r := w.asIdeal.absNorm
  have hr : 0 < r := zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm w)
  have hprod : (∏ p ∈ r.primeFactors, (p : 𝓞 K) ^ r.factorization p) ∈ w.asIdeal := by
    simp only [← Nat.cast_pow]
    rw [← Nat.cast_prod, ← Nat.prod_primeFactors_pow_factorization hr.ne']
    exact w.asIdeal.absNorm_mem
  obtain ⟨p,hp,hd⟩ := Ideal.IsPrime.prod_mem_iff.mp hprod
  apply mem_above.mpr
  refine ⟨p,Finset.mem_biUnion.mpr ⟨v,hv,hp⟩,Nat.prime_of_mem_primeFactors hp,?_⟩
  rw [ne_eq,place_nat_one]
  exact not_not.mpr (w.isPrime.mem_of_pow_mem _ hd)

theorem local_sum_away (S : Finset (FinitePlace K)) {x : K} (hx : x ≠ 0) :
    (∑ v : Moving.Place S, localLog v x) =
      ModelHeight.away S (fun v => -Real.log (v x)) / Module.finrank ℚ K := by
  let z := fun _ : Unit => x
  have hz : z ≠ 0 := fun h => hx (congrFun h ())
  have h := height_split S hz
  rw [Height.logHeight_eq_zero_of_subsingleton,localSum_eq] at h
  simp only [outside,supNorm,z,ciSup_const] at h
  simp only [localLog,← Finset.sum_div,ModelHeight.away,finsum_neg_distrib,Finset.sum_neg_distrib]
  congr 1
  linarith!

theorem sum_of_logs (T : Finset ℕ) {b : ℤ} (hb : b ≠ 0) :
    (∑ v : Moving.Place (above K T), localLog v (b : K)) = untruncated T b := by
  rw [local_sum_away _ (Int.cast_ne_zero.mpr hb),away_untruncated _ _ _ hb]

theorem shifted_limit {u v : ℕ → ℝ} {m : ℕ → ℕ} {L : ℝ}
    (h : Sublinear m (fun n => u n - v n))
    (g : Tendsto (fun n => v n / (m n : ℝ)) atTop (𝓝 L)) :
    Tendsto (fun n => u n / (m n : ℝ)) atTop (𝓝 L) := by
  unfold Sublinear at h
  simpa only [sub_div,sub_add_cancel,zero_add] using h.add g

theorem small_fixed {m : ℕ → ℕ} (hm : StrictMono m) :
    SmallMap m (constantGerm K) := by
  intro x y hy
  have he := emit_eq.mp (show emit K (fun _ => x) = emit K y from hy)
  apply (sublinear_const hm (Height.logHeight₁ x)).congr'
  filter_upwards [he] with n hn
  rw [← hn]

theorem PrimeBound.eval_total (hprim : PrimeBound f) (hpos : 0 < f.s)
    (hc : c < f.M) (P : Split (f.W c) p l) (z : ℕ → Fin k → ℤ)
    {m : ℕ → ℕ} (hm : StrictMono m)
    (he : Sublinear (fun n => f.M*m n+c)
      (fun n => logErrorAt a (f.M*m n+c) (z (f.M*m n+c))))
    (G : RingOf K f.s l) (hSq : Squarefree G)
    (b : ℕ → ℤ) (hb : emit K (fun n => (b n : K)) = observe f (constantGerm K) P z m G) :
    ∃ S : Finset (FinitePlace K), Weighted.Admissible f S ∧ (∀ᶠ n in atTop, b n ≠ 0) ∧
    Tendsto (fun n => logR1 (b n) / (m n : ℝ)) atTop (𝓝 (Weighted.total f P S G)) ∧
    Tendsto (fun n => logsf (b n) / (m n : ℝ)) atTop (𝓝 (Weighted.total f P S G)) ∧
    Tendsto (fun n => lograd (b n) / (m n : ℝ)) atTop (𝓝 (Weighted.total f P S G)) := by
  obtain ⟨U,hU⟩ := admissible_exists f
  obtain ⟨T,hT⟩ := above_superset U
  have had := admissible_mono f hU hT
  let _ : Countable K := Finsupp.Countable.of_moduleFinite (R := ℚ)
  obtain ⟨hne,h₁,hsf,hrad⟩ := hprim.eval_away hpos hc P z hm he (constantGerm K)
    (finite_constant K) (fun _ => rfl) (small_fixed hm) G hSq.ne_zero hSq b hb T
    (theta_off P G T had)
  have hl (w : Moving.Place (above K T)) :=
    (local_growth f P (constantGerm K) z (fun _ => rfl) hm he (small_fixed hm)
      hpos had w G hSq.ne_zero _ hb).2
  have h : Tendsto (fun n => untruncated T (b n) / (m n : ℝ)) atTop
      (𝓝 (Weighted.total f P (above K T) G)) := by
    apply (tendsto_finsetSum Finset.univ (fun w _ => hl w)).congr'
    filter_upwards [hne] with n hn
    rw [← Finset.sum_div,sum_of_logs _ hn]
  exact ⟨_,had,hne,shifted_limit h₁ h,shifted_limit hsf h,shifted_limit hrad h⟩

end RPH.SimplePrime
