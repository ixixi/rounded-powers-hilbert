module

public import RPH.Uniform
public import Mathlib.RingTheory.Trace.Basic

@[expose] public section


/-! A uniform choice of a separating weighted sum of conjugates.  A
one-parameter integer curve through the basis coordinates suffices. -/
noncomputable section
open Polynomial Module
open scoped Classical
namespace RPH.Conjugate
variable {k r : ℕ} {K L ι : Type} [Field K] [NumberField K] [Field L] [CharZero L] [Fintype ι]

abbrev Emb (K L : Type) [Field K] [CharZero K] [Field L] [CharZero L] := K →ₐ[ℚ] L

def value (c : K) (x : Emb K L → L) : L := ∑ σ, σ c * x σ

def curve (b : Basis (Fin r) ℚ K) (t : ℕ) : K :=
  ∑ i : Fin r, b i * (t : K)^i.val

theorem curve_value (b : Basis (Fin r) ℚ K) (x : Emb K L → L) (t : ℕ) :
    value (curve b t) x = ∑ i : Fin r, value (b i) x * (t : L)^i.val := by
  simp only [value,curve,map_sum,map_mul,map_pow,map_natCast,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun σ _ => ?_
  ring

theorem coordinates_injective (b : Basis (Fin r) ℚ K) :
    Function.Injective (fun x : Emb K L → L => fun i => value (b i) x) := by
  intro x y h
  refine funext ((Fintype.linearIndependent_iffₛ.mp
    (linearIndependent_algHom_toLinearMap ℚ K L)) x y ?_)
  apply b.ext
  intro i
  have he : value (b i) x = value (b i) y := congrFun h i
  simpa only [value,LinearMap.sum_apply,LinearMap.smul_apply,AlgHom.toLinearMap_apply,
    smul_eq_mul,mul_comm] using he

def poly (b : Basis (Fin r) ℚ K) (x : Emb K L → L) : L[X] :=
  ∑ i : Fin r, monomial i.val (value (b i) x)

theorem poly_injective (b : Basis (Fin r) ℚ K) : Function.Injective (poly (L := L) b) := by
  have hc (x : Emb K L → L) (i : Fin r) : (poly b x).coeff i.val = value (b i) x := by
    rw [poly,finsetSum_coeff,Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      exact coeff_monomial.trans (ite_eq_right (fun h => hj (Fin.ext h)))
    · simp
  intro x y h
  apply coordinates_injective b
  funext i
  exact (hc x i).symm.trans ((congrArg (fun P : L[X] => P.coeff i.val) h).trans (hc y i))

theorem separate (b : Basis (Fin r) ℚ K) (x : ι → Emb K L → L) (hx : Function.Injective x) :
    ∃ t : ℕ, t ≤ Labels.bound (Fintype.card ι) r ∧ Function.Injective (value (curve b t) ∘ x) := by
  have hd (i : ι) : (poly b (x i)).natDegree ≤ r :=
    natDegree_sum_le_of_forall_le _ _ fun j _ =>
      (natDegree_monomial_le _).trans j.isLt.le
  have hi := (poly_injective b).comp hx
  obtain ⟨t,ht,h,_⟩ := Labels.separate_both hi hi hd hd
  exact ⟨t,ht,by simpa only [Function.comp_def,poly,eval_finsetSum,eval_monomial,curve_value] using h⟩

theorem trace_value [IsAlgClosed L] (c y : K) :
    value c (fun σ : Emb K L => σ y) = algebraMap ℚ L (Algebra.trace ℚ K (c * y)) := by
  rw [trace_eq_sum_embeddings L]
  simp only [value,map_mul]

def evaluate (w : Fin k → L) (σ : Emb K L) : Params k K →+* L :=
  MvPolynomial.eval₂Hom σ.toRingHom w

def Valid (F : Family k K) (w : Fin k → L) (x : Emb K L → L) : Prop :=
  ∀ σ, (F.map (evaluate w σ)).IsRoot (x σ)

abbrev Tuples (F : Family k K) (w : Fin k → L) := {x // Valid F w x}

theorem tuples_card [IsAlgClosed L] {F : Family k K} (hm : F.Monic) (w : Fin k → L) :
    Nat.card (Tuples F w) ≤ (F.natDegree) ^ finrank ℚ K ∧ Finite (Tuples F w) := by
  let p (σ : Emb K L) := F.map (evaluate w σ)
  let Ω := (σ : Emb K L) → ↥(p σ).roots.toFinset
  let e : Tuples F w → Ω := fun x σ =>
    ⟨x.val σ,Multiset.mem_toFinset.mpr ((mem_roots (hm.map _).ne_zero).mpr (x.property σ))⟩
  have hi : Function.Injective e := by
    intro x y h
    exact Subtype.ext (funext fun σ => congrArg Subtype.val (congrFun h σ))
  have hf : Finite (Tuples F w) := Finite.of_injective _ hi
  refine ⟨(Nat.card_le_card_of_injective _ hi).trans ?_,hf⟩
  rw [Nat.card_eq_fintype_card,Fintype.card_pi]
  have h (σ : Emb K L) : Fintype.card ↥(p σ).roots.toFinset ≤ F.natDegree := by
    rw [Fintype.card_coe]
    exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (natDegree_map_le.trans le_rfl))
  simpa only [Finset.prod_const,Finset.card_univ,Emb,AlgHom.card] using
    Finset.prod_le_prod (s := Finset.univ) (fun σ _ => h σ)

theorem specialized_tuple {F : Family k K} {z : Fin k → ℤ} {y : K}
    (hy : (specialize F z).IsRoot y) :
    Valid F (fun i => (z i : L)) (fun σ => σ y) := by
  intro σ
  have h : evaluate (fun i => (z i : L)) σ =
      σ.toRingHom.comp (MvPolynomial.eval (fun i => (z i : K))) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [evaluate]
    · intro i
      simp [evaluate]
  rw [h,← Polynomial.map_map]
  exact hy.map (f := σ.toRingHom)

end RPH.Conjugate
