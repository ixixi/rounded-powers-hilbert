module

public import RPH.ConstantFields

@[expose] public section


/-! Denominators can be chosen over the smaller field. Integrality
over a localization of a polynomial ring supplies this fact without
restricting the support of the projected functions. -/
noncomputable section
open scoped Classical nonZeroDivisors
open IntermediateField
namespace RPH.Constants
variable {d s : ℕ} {K L : Type} [Field K] [Field L]

def denominators (s : ℕ) (ι : K →+* L) : Submonoid (Params s L) :=
  (Params s K)⁰.map (MvPolynomial.map ι)

theorem denominators_le (s : ℕ) (ι : K →+* L) :
    denominators s ι ≤ (Params s L)⁰ := by
  rintro _ ⟨q,hq,rfl⟩
  exact mem_nonZeroDivisors_of_ne_zero ((map_ne_zero_iff _
    (MvPolynomial.map_injective ι ι.injective)).mpr (nonZeroDivisors.ne_zero hq))

abbrev localRing (s : ℕ) (ι : K →+* L) :=
  Localization.subalgebra (Functions s L) (denominators s ι) (denominators_le s ι)

theorem local_iff (ι : K →+* L) (x : Functions s L) :
    x ∈ localRing s ι ↔ ∃ (q : Params s K) (p : Params s L), q ≠ 0 ∧
      x = pol p / changeField s ι (pol q) := by
  rw [localRing, ← Localization.subalgebra.ofField_eq]
  constructor
  · rintro ⟨p,_,⟨q,hq,rfl⟩,he⟩
    exact ⟨q,p,nonZeroDivisors.ne_zero hq,by rw [change_pol, div_eq_mul_inv]; exact he⟩
  · rintro ⟨q,p,hq,rfl⟩
    refine ⟨p, _, ⟨q, mem_nonZeroDivisors_of_ne_zero hq, rfl⟩, ?_⟩
    rw [change_pol, div_eq_mul_inv]

theorem change_mem (ι : K →+* L) (x : Functions s K) :
    changeField s ι x ∈ localRing s ι := by
  obtain ⟨p,q,hq,rfl⟩ := IsFractionRing.div_surjective (Params s K) x
  apply (local_iff _ _).mpr
  refine ⟨q, MvPolynomial.map ι p, nonZeroDivisors.ne_zero hq, ?_⟩
  rw [map_div₀, ← change_pol]

theorem eval_mem (Y : Fin d → Functions s L) (p : Params d L) :
    MvPolynomial.aeval Y p ∈ adjoin L (Set.range Y) := by
  apply algebra_adjoin_le_adjoin
  rw [← MvPolynomial.aeval_range]
  exact ⟨p,rfl⟩

theorem eval_local (ι : K →+* L) (Y : Fin d → Functions s K) :
    ∃ f : Params d L →+* localRing s ι,
      (algebraMap (localRing s ι) (Functions s L)).comp f =
      (MvPolynomial.aeval (fun i => changeField s ι (Y i))).toRingHom := by
  let Z : Fin d → localRing s ι := fun i => ⟨_,change_mem ι (Y i)⟩
  let f := MvPolynomial.eval₂Hom
    ((algebraMap (Params s L) (localRing s ι)).comp MvPolynomial.C) Z
  refine ⟨f, ?_⟩
  apply MvPolynomial.ringHom_ext
  · intro c
    simp only [f, RingHom.comp_apply, MvPolynomial.eval₂Hom_C,
      AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, MvPolynomial.aeval_C]
    rfl
  · intro i
    simp only [f, RingHom.comp_apply, MvPolynomial.eval₂Hom_X',
      AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, MvPolynomial.aeval_X]
    rfl

theorem scale_function (ι : K →+* L) (Y : Fin d → Functions s K)
    (hy : AlgebraicIndependent L (fun i => changeField s ι (Y i)))
    {x : Functions s L} {F : Family d L} (hd : 2 ≤ F.natDegree)
    (he : F.eval₂ (MvPolynomial.aeval (fun i => changeField s ι (Y i))).toRingHom x = 0) :
    ∃ b ∈ adjoin L (Set.range fun i => changeField s ι (Y i)),
      b ≠ 0 ∧ b * x ∈ localRing s ι := by
  let : NormalizedGCDMonoid (Params s L) := Classical.arbitrary _
  have : IsIntegrallyClosed (localRing s ι) :=
    isIntegrallyClosed_of_isLocalization _ (denominators s ι) (denominators_le s ι)
  obtain ⟨f,hf⟩ := eval_local ι Y
  let Z := fun i => changeField s ι (Y i)
  let g : Params d L →+* Functions s L := (MvPolynomial.aeval Z).toRingHom
  have hn : F ≠ 0 := fun h => by rw [h, Polynomial.natDegree_zero] at hd; omega
  have hgi : Function.Injective g := algebraicIndependent_iff_injective_aeval.mp hy
  refine ⟨g F.leadingCoeff, eval_mem Z _, (map_ne_zero_iff g hgi).mpr
    (Polynomial.leadingCoeff_ne_zero.mpr hn), ?_⟩
  have hi : IsIntegral (localRing s ι) (g F.leadingCoeff * x) := by
    refine ⟨F.integralNormalization.map f, (Polynomial.monic_integralNormalization hn).map f, ?_⟩
    rw [Polynomial.eval₂_map, hf]
    exact Polynomial.integralNormalization_eval₂_eq_zero g he fun _ h =>
      (map_eq_zero_iff g hgi).mp h
  obtain ⟨a,ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  rw [← ha]
  exact a.property

theorem denominator_witness (ι : K →+* L) (Y : Fin d → Functions s K)
    (hy : AlgebraicIndependent L (fun i => changeField s ι (Y i)))
    {x : Functions s L}
    (hx : IsAlgebraic (adjoin L (Set.range fun i => changeField s ι (Y i))) x)
    (hn : x ∉ adjoin L (Set.range fun i => changeField s ι (Y i))) :
    ∃ (q : Params s K) (p : Params s L),
      IsAlgebraic (adjoin L (Set.range fun i => changeField s ι (Y i)))
        (pol p / changeField s ι (pol q)) ∧
      pol p / changeField s ι (pol q) ∉ adjoin L (Set.range fun i => changeField s ι (Y i)) := by
  obtain ⟨F, -, hd, he⟩ := Image.equation hy hx hn
  obtain ⟨b,hb,hne,hl⟩ := scale_function ι Y hy hd he
  obtain ⟨q,p,-,h⟩ := (local_iff ι _).mp hl
  refine ⟨q,p,?_⟩
  rw [← h]
  let T := adjoin L (Set.range fun i => changeField s ι (Y i))
  have hb' : IsAlgebraic T b := isAlgebraic_algebraMap (⟨b,hb⟩ : T)
  exact ⟨hb'.mul hx, fun h' => hn (by simpa [hne] using T.div_mem h' hb)⟩

end RPH.Constants
