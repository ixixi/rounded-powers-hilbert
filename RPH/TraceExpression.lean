module

public import RPH.AdditiveResultant
public import RPH.TraceModel

@[expose] public section


/-! Compute the full product by iterating fixed-size Sylvester determinants. -/
noncomputable section
open Polynomial Module
open scoped Classical
namespace RPH.Trace
open Conjugate RPH.Additive
variable {k r d : ℕ} {K L R S : Type} [Field K] [NumberField K] [Field L] [CharZero L]
  [CommRing R] [CommRing S]

def expression (d : ℕ) (P : Fin r → R[X]) (u : Fin r → R) : R[X] :=
  Additive.all d r fun i => resize d (P i) (u i)

theorem expression_map (d : ℕ) (P : Fin r → R[X]) (u : Fin r → R) (φ : R →+* S) :
    (expression d P u).map φ = expression d (fun i => (P i).map φ) (φ ∘ u) := by
  simp only [expression,all_map,resize_map,Function.comp_apply]

omit [CharZero L] in
theorem roots_numbered [IsAlgClosed L] {p : L[X]} (hm : p.Monic) (hs : p.Separable)
    (hd : p.natDegree = d) :
    ∃ y : Fin d → L, Function.Injective y ∧ (∀ x, p.IsRoot x ↔ ∃ i, x = y i) ∧ p = lin y := by
  have hc : Fintype.card (Fin d) = Fintype.card ↥p.roots.toFinset := by
    rw [Fintype.card_fin,Fintype.card_coe,Multiset.toFinset_card_of_nodup (nodup_roots hs),
      ← (IsAlgClosed.splits p).natDegree_eq_card_roots,hd]
  let e := Fintype.equivOfCardEq hc
  let y : Fin d → L := fun i => (e i).val
  have hi : Function.Injective y := Subtype.val_injective.comp e.injective
  have he (x : L) : p.IsRoot x ↔ ∃ i, x = y i := by
    rw [← mem_roots hm.ne_zero,← Multiset.mem_toFinset]
    constructor
    · intro h
      exact ⟨e.symm ⟨x,h⟩,(congrArg Subtype.val (e.apply_symm_apply ⟨x,h⟩)).symm⟩
    rintro ⟨i,rfl⟩
    exact (e i).property
  have hr : p.roots = Finset.univ.val.map y := by
    refine (Multiset.Nodup.ext (nodup_roots hs) (Multiset.Nodup.map hi Finset.univ.nodup)).mpr ?_
    intro x
    simp only [mem_roots hm.ne_zero,he,Multiset.mem_map,Finset.mem_val,Finset.mem_univ,true_and]
    exact exists_congr fun i => eq_comm
  refine ⟨y,hi,he,?_⟩
  rw [(IsAlgClosed.splits p).eq_prod_roots_of_monic hm,hr,Multiset.map_map]
  rfl

theorem tuple_eval [IsAlgClosed L] {F : Family k K} (hm : F.Monic)
    {w : Fin k → L} (hs : ∀ σ : Emb K L, (F.map (evaluate w σ)).Separable)
    [Fintype (Tuples F w)] (e : Fin r ≃ Emb K L) (c : K) :
    expression F.natDegree (fun i => F.map (evaluate w (e i))) (fun i => e i c) =
      product F w c := by
  choose x hi he hp using fun σ => roots_numbered (hm.map _) (hs σ) (hm.natDegree_map _)
  let u : (Emb K L → Fin F.natDegree) → Tuples F w := fun f =>
    ⟨fun σ => x σ (f σ),fun σ => (he σ _).mpr ⟨f σ,rfl⟩⟩
  have hb : Function.Bijective u := by
    constructor
    · intro f g h
      exact funext fun σ => hi σ (congrArg (fun v : Tuples F w => v.val σ) h)
    intro v
    choose f hf using fun σ => (he σ _).mp (v.property σ)
    exact ⟨f,Subtype.ext (funext fun σ => (hf σ).symm)⟩
  let b := Equiv.ofBijective u hb
  let a := Equiv.arrowCongr e (Equiv.refl (Fin F.natDegree))
  simp only [expression,hp,resize_lin]
  rw [all_lin,lin,product,← Equiv.prod_comp (a.trans b)]
  refine Finset.prod_congr rfl fun f _ => ?_
  congr 2
  rw [value,← e.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  change e i c * x (e i) (f i) = e i c * x (e i) (f (e.symm (e i)))
  rw [e.symm_apply_apply]

theorem indets_independent (k : ℕ) (K : Type) [Field K] [NumberField K] :
    AlgebraicIndependent ℚ (indets k K) := by
  rw [algebraicIndependent_iff_injective_aeval]
  have he : (MvPolynomial.aeval (indets k K) : Params k ℚ →ₐ[ℚ] Ω k K).toRingHom =
      rationalInclusion k K := by
    apply MvPolynomial.ringHom_ext'
    · exact Subsingleton.elim _ _
    intro i
    simp [rationalInclusion,indets]
  change Function.Injective ((MvPolynomial.aeval (indets k K) : Params k ℚ →ₐ[ℚ] Ω k K).toRingHom)
  rw [he]
  exact (algebraMap (Functions k K) (Ω k K)).injective.comp
    ((IsFractionRing.injective (Params k K) _).comp
      (MvPolynomial.map_injective _ (algebraMap ℚ K).injective))

theorem separable_at {F : Family k K} (hs : (generic F).Separable)
    (σ : Emb K (Ω k K)) : (F.map (evaluate (indets k K) σ)).Separable := by
  let : Algebra K (Ω k K) := σ.toRingHom.toAlgebra
  let : SMul K (Ω k K) := Algebra.toSMul
  let : SMul ℚ (Ω k K) := Algebra.toSMul
  have : IsScalarTower ℚ K (Ω k K) := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have hi : Function.Injective (evaluate (indets k K) σ) :=
    algebraicIndependent_iff_injective_aeval.mp ((indets_independent k K).extendScalars K)
  let j : Functions k K →+* Ω k K := IsFractionRing.lift hi
  have he : j.comp (algebraMap (Params k K) _) = evaluate (indets k K) σ :=
    RingHom.ext fun a => IsFractionRing.lift_algebraMap (K := Functions k K) hi a
  rw [← he,← Polynomial.map_map]
  exact hs.map

end RPH.Trace
