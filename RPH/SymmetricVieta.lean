module

public import RPH.SymmetricProduct
public import RPH.ResultantEstimate

@[expose] public section


/-! Descent and specialization commute for the same universal polynomial.
Vieta is applied only after multiplying all roots by the normalized leading coefficient. -/
noncomputable section
open Polynomial Equiv
open scoped Classical
namespace RPH.Symmetric
open Bounds Labels
variable {k d : ℕ} {K L R S α : Type} [Field K] [Field L] [CommRing R] [CommRing S] [Fintype α]

def vieta (p : R[X]) (d : ℕ) (i : Fin d) : R :=
  p.coeff d ^ i.val * ((-1) ^ (i.val+1) * p.coeff (d - (i.val+1)))

theorem vieta_map (p : R[X]) (d : ℕ) (φ : R →+* S) :
    φ ∘ vieta p d = vieta (p.map φ) d := by
  funext
  simp [vieta]

theorem vieta_roots [IsAlgClosed L] (q : L[X]) (hd : q.natDegree = d) (i : Fin d) :
    vieta q d i = (q.roots.map (fun r => q.leadingCoeff * r)).esymm (i.val+1) := by
  have h : i.val + 1 ≤ q.natDegree := hd.symm ▸ i.isLt
  have he : (-1 : L)^(i.val+1) * q.coeff (q.natDegree - (i.val+1)) =
      q.leadingCoeff * q.roots.esymm (i.val+1) := by
    rw [coeff_eq_esymm_roots_of_splits (IsAlgClosed.splits q) (Nat.sub_le _ _),
      Nat.sub_sub_self h,← mul_assoc,mul_left_comm,← mul_pow,← pow_two,neg_one_sq,one_pow,mul_one]
  change vieta q d i =
    (q.roots.map (fun r => q.leadingCoeff • r)).esymm (i.val+1)
  rw [← Multiset.pow_smul_esymm,smul_eq_mul,pow_succ,mul_assoc]
  unfold vieta
  rw [hd] at he
  rw [he,leadingCoeff,hd]

def built (p : R[X]) (d t s j : ℕ) : R[X] :=
  (lifted d t s j).map (subst (vieta p d))

theorem built_map (p : R[X]) (d t s j : ℕ) (φ : R →+* S) :
    (built p d t s j).map φ = built (p.map φ) d t s j := by
  rw [built,built,Polynomial.map_map,subst_comp,vieta_map]

theorem built_roots [IsAlgClosed L] (q : L[X]) (hd : q.natDegree = d) (x : α → L)
    (hc : Fintype.card α = d)
    (hx : Finset.univ.val.map x = q.roots.map (fun r => q.leadingCoeff * r)) (t s j : ℕ) :
    built q d t s j = Labels.resolvent x t s j := by
  have hm : Finset.univ.val.map (x ∘ (numbering hc).symm) = Finset.univ.val.map x := by
    rw [← Multiset.map_map x (numbering hc).symm,Multiset.map_univ_val_equiv]
  have hv : vieta q d = fun i : Fin d =>
      (Finset.univ.val.map (x ∘ (numbering hc).symm)).esymm (i.val+1) := by
    rw [hm,hx]
    exact funext (vieta_roots q hd)
  rw [built,hv,lift_eval,expr_labels]

theorem root_values {p : L[X]} (hp : p.Separable) (e : α ≃ RootSpace p) :
    Finset.univ.val.map (fun i => (e i).val) = p.aroots (AlgebraicClosure L) := by
  change Finset.univ.val.map (Subtype.val ∘ e) = _
  rw [← Multiset.map_map Subtype.val e,Multiset.map_univ_val_equiv]
  refine (Multiset.Nodup.ext (Multiset.Nodup.map Subtype.val_injective Finset.univ.nodup)
    (nodup_roots hp.map)).mpr ?_
  intro a
  simp only [Multiset.mem_map,Finset.mem_val,Finset.mem_univ,true_and]
  change (∃ i : RootSpace p, i.val = a) ↔ _
  simp [RootSpace,mem_rootSet]

theorem specialization {F : Family k K} (hf : F ≠ 0)
    (φ : Params k K →+* L) (hd : (F.map φ).natDegree = F.natDegree)
    (hs : (F.map φ).Separable) (e : α ≃ RootSpace (F.map φ)) (t s j : ℕ) :
    ((built (normalized F) F.natDegree t s j).map φ).map
        (algebraMap L (AlgebraicClosure L)) =
      Labels.resolvent (scaled (F.map φ) (φ (normalized F).leadingCoeff) ∘ e) t s j := by
  let ψ := algebraMap L (AlgebraicClosure L)
  let q := ((normalized F).map φ).map ψ
  have hc : Fintype.card α = F.natDegree :=
    (Fintype.card_congr e).trans
      ((card_rootSet_eq_natDegree hs (IsAlgClosed.splits _)).trans hd)
  let b := ψ (φ (MvPolynomial.C (pivot F)⁻¹))
  have hb : b ≠ 0 := (map_ne_zero (ψ.comp (φ.comp MvPolynomial.C))).mpr (inv_ne_zero (pivot_ne hf))
  have hq : q = C b * ((F.map φ).map ψ) := by
    simp only [q,b,normalized,scalar,Polynomial.map_mul,Polynomial.map_C]
  have hqd : q.natDegree = F.natDegree := by
    rw [hq,natDegree_C_mul hb,natDegree_map_eq_of_injective ψ.injective,hd]
  have hl : q.leadingCoeff = ψ (φ (normalized F).leadingCoeff) := by
    rw [leadingCoeff,hqd]
    unfold q
    rw [coeff_map,coeff_map,leadingCoeff,normalized_nat hf]
  have hr : q.roots = (F.map φ).aroots (AlgebraicClosure L) := by
    rw [hq,roots_C_mul _ hb]
  rw [built_map,built_map]
  apply built_roots q hqd _ hc
  rw [hr,hl,← root_values hs e,Multiset.map_map]
  rfl

end RPH.Symmetric
