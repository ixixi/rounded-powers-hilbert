module

public import RPH.GenericIndependence
public import Mathlib.LinearAlgebra.Countable

@[expose] public section


/-! Genericity for all Laurent monomials with affine factors.
A single nonzero coefficient must be preserved on every subsequence;
the whole field is never specialized at a common time. -/
noncomputable section
open NumberField Height Filter Module RPH.Projection RPH.Moving RPH.Parameters
open RPH.GenericBox RPH.GenericTranslation RPH.GenericGerms RPH.GenericBounds
open RPH.GenericObservations RPH.GenericIndependence
open scoped Classical Topology
namespace RPH.Genericity
variable {k p l c s : ℕ} {K E ι : Type} [Field K] [NumberField K] [Field E]
    {a : ℕ → Fin k → ℝ} (f : LocalFrame a K) {m : ℕ → ℕ}

theorem small_restrict (φ : E →+* Sequences K) (hs : SmallMap m φ)
    {r : ℕ → ℕ} (hr : StrictMono r) :
    SmallMap (m ∘ r) ((restrict K hr).comp φ) := by
  obtain ⟨G,hG⟩ := lift_exists K
  intro b y hy
  have he := emit_eq.mp (show emit K (G (φ b) ∘ r) = emit K y by
    rw [← restrict_emit hr,hG]
    exact hy)
  apply Tendsto.congr' _ ((hs b _ (hG _).symm).restrict hr)
  filter_upwards [he] with n hn
  change logHeight₁ ((G (φ b) ∘ r) n) / _ = _
  rw [hn]

theorem nonzero [Countable E] [CharZero E] [Algebra K E]
    (st : FixedST K) (φ : E →+* Sequences K)
    (hφ : ∀ a : K, φ (algebraMap K E a) = emit K (fun _ => a))
    (P : Split (f.W c) p l) (z : ℕ → Fin k → ℤ) (hm : StrictMono m)
    (he : Sublinear (fun n => f.M*m n+c)
      (fun n => logErrorAt a (f.M*m n+c) (z (f.M*m n+c))))
    (hs : SmallMap m φ)
    (F : Index f.s l →₀ E) (hF : F ≠ 0)
    (y : Index f.s l → ℕ → K) (hy : ∀ i ∈ F.support, φ (F i) = emit K (y i)) :
    ∀ᶠ n in atTop, ∑ i ∈ F.support, y i n * mon (atT f (m n)) (atZ f P z (m n)) i ≠ 0 := by
  by_contra h
  obtain ⟨q,hq,hq'⟩ := extraction_of_frequently_atTop (not_eventually.mp h)
  let ψ := (restrict K hq).comp φ
  let X := mon (tG f (m ∘ q)) (zG f P z (m ∘ q))
  obtain ⟨r,hr,hu⟩ := restrict_regular ψ X
  let θ := (restrict K hr).comp ψ
  let m' := (m ∘ q) ∘ r
  let Z := mon (tG f m') (zG f P z m')
  have hX : restrict K hr ∘ X = Z := by
    funext i
    simp only [Function.comp_apply,X,Z,mon,powProduct,map_mul,map_prod,map_pow,tG,zG,restrict_emit]
    rfl
  rw [hX] at hu
  let _ := θ.toAlgebra
  have hθ (a : K) : θ (algebraMap K E a) = emit K (fun _ => a) := by
    simp only [θ,ψ,RingHom.comp_apply,hφ,restrict_emit]
    rfl
  have hi : LinearIndependent E Z := stable_independent f st θ hθ P z
    ((hm.comp hq).comp hr) ((he.restrict hq).restrict hr)
    (small_restrict _ (small_restrict _ hs hq) hr) hu
  have hz : ∑ i ∈ F.support, F i • Z i = 0 := by
    have h₁ (i) (hi : i ∈ F.support) : F i • Z i =
        emit K (fun n => y i (q (r n)) * mon (atT f (m' n)) (atZ f P z (m' n)) i) := by
      rw [Algebra.smul_def]
      change θ (F i) * _ = _
      have he' : θ (F i) = emit K (fun n => y i (q (r n))) := by
        simp only [θ,ψ,RingHom.comp_apply,hy i hi,restrict_emit]
        rfl
      rw [he']
      have hm' := emit_mon (fun n => atT f (m' n)) (fun n => atZ f P z (m' n)) i
      rw [show Z i = _ from hm',← map_mul]
      rfl
    rw [Finset.sum_congr rfl h₁,← map_sum,← map_zero (emit K),emit_eq]
    refine Eventually.of_forall fun n => ?_
    rw [Finset.sum_apply]
    exact not_not.mp (hq' (r n))
  obtain ⟨i,hi'⟩ := Finsupp.support_nonempty_iff.mpr hF
  exact (Finsupp.mem_support_iff.mp hi') ((linearIndependent_iff'.mp hi) _ _ hz i hi')

theorem countable_field [Countable ι] (I : Ideal (MvPolynomial ι K)) [I.IsPrime] :
    Countable (FractionRing (MvPolynomial ι K ⧸ I)) := by
  let _ : Countable K := Finsupp.Countable.of_moduleFinite (R := ℚ)
  let _ : Countable (MvPolynomial ι K) := Function.Injective.countable
    (f := fun F : MvPolynomial ι K => AddMonoidAlgebra.coeff F)
    (fun _ _ h => MvPolynomial.ext _ _ (fun i => DFunLike.congr_fun h i))
  let A := MvPolynomial ι K ⧸ I
  let _ : Countable A := Function.Surjective.countable (Ideal.Quotient.mk_surjective (I := I))
  let D (b : A × A) : FractionRing A := algebraMap A _ b.1 / algebraMap A _ b.2
  have hD : Function.Surjective D := by
    intro x
    obtain ⟨p,q,_,h⟩ := IsFractionRing.div_surjective A x
    exact ⟨(p,q),h⟩
  exact hD.countable

theorem parameter_nonzero [Finite ι] (st : FixedST K)
    (P : Split (f.W c) p l) (z : ℕ → Fin k → ℤ) (hm : StrictMono m)
    (he : Sublinear (fun n => f.M*m n+c)
      (fun n => logErrorAt a (f.M*m n+c) (z (f.M*m n+c))))
    (x : ℕ → ι → K) (hx : ∀ i, Sublinear m (fun n => logHeight₁ (x n i))) (h : Generic x) :
    let _ := prime x h
    ∃ φ : FractionRing (MvPolynomial ι K ⧸ equations x) →+* Sequences K,
    (∀ Q : MvPolynomial ι K, φ (algebraMap _ _ (Ideal.Quotient.mk (equations x) Q)) = ev x Q) ∧
    ∀ F : Index f.s l →₀ FractionRing (MvPolynomial ι K ⧸ equations x), F ≠ 0 →
      ∀ y : Index f.s l → ℕ → K, (∀ i ∈ F.support, φ (F i) = emit K (y i)) →
        ∀ᶠ n in atTop, ∑ i ∈ F.support, y i n * mon (atT f (m n)) (atZ f P z (m n)) i ≠ 0 := by
  intro hp
  let A := MvPolynomial ι K ⧸ equations x
  let L := FractionRing A
  let ρ : K →+* L := (algebraMap A L).comp ((Ideal.Quotient.mk (equations x)).comp MvPolynomial.C)
  let _ : Algebra K L := ρ.toAlgebra
  let _ : CharZero L := by
    constructor
    intro i j h
    exact Nat.cast_injective (R := K) (ρ.injective (by simpa only [map_natCast] using h))
  let _ : Countable L := countable_field (equations x)
  obtain ⟨φ,hφ,hs⟩ := small_field x hm hx h
  refine ⟨φ,hφ,?_⟩
  have hc (a : K) : φ (algebraMap K L a) = emit K (fun _ => a) := by
    change φ (algebraMap A L (Ideal.Quotient.mk (equations x) (MvPolynomial.C a))) = _
    rw [hφ]
    change emit K (fun n => MvPolynomial.eval (x n) (MvPolynomial.C a)) = _
    simp only [MvPolynomial.eval_C]
  have ht : SmallMap m φ := by
    intro a y hy
    by_cases ha : a = 0
    · rw [ha,map_zero] at hy
      have hzero := emit_eq.mp (hy.symm.trans (map_zero (emit K)).symm)
      apply Tendsto.congr' _ (sublinear_const hm (logHeight₁ (0 : K)))
      filter_upwards [hzero] with n hn
      rw [hn]; rfl
    obtain ⟨y',hy',_,h'⟩ := hs _ ha
    apply Tendsto.congr' _ h'
    filter_upwards [emit_eq.mp (hy'.symm.trans hy)] with n hn
    rw [hn]
  exact nonzero f st φ hc P z hm he ht

end RPH.Genericity

