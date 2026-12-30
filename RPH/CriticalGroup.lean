module

public import RPH.CriticalOpen
public import RPH.CriticalScale

@[expose] public section


/-! Noncollision of critical values with any prescribed finite set of nonzero shifts. -/
noncomputable section
open Polynomial
open scoped Classical
namespace RPH.Critical

variable {A K : Type} [Field A] [Field K] [CharZero K] [IsAlgClosed K] [Algebra A K]
variable {d : ℕ}

def groupPoly (d : ℕ) (S : Finset A) : Params (d-1) A :=
  let F : Family (d-1) A := form d MvPolynomial.X
  let T := values (d-1) d F.derivative F
  disc (d-1) T * ∏ s ∈ S, shift (d-1) T (MvPolynomial.C s)

theorem groupPoly_test (hd : 2 ≤ d) (S : Finset A) (v : Fin (d-1) → K) :
    MvPolynomial.aeval v (groupPoly d S) ≠ 0 ↔
      Simple (form d v).derivative (form d v) ∧
      ∀ s ∈ S, Avoid (form d v) (algebraMap A K s) := by
  let φ : Params (d-1) A →+* K := (MvPolynomial.aeval v).toRingHom
  have he : (form d (MvPolynomial.X : Fin (d-1) → Params (d-1) A)).map φ = form d v := by
    rw [form_map]
    simp only [φ,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,MvPolynomial.aeval_X]
  have hc (s : A) : φ (MvPolynomial.C s) = algebraMap A K s := MvPolynomial.aeval_C _ _
  have hh : (form d v).derivative.natDegree = d-1 := by rw [natDegree_derivative,form_degree hd]
  have hm : 0 < d-1 := by omega
  have hv := (form_degree hd v).le
  change φ (groupPoly d S) ≠ 0 ↔ _
  simp only [groupPoly,map_mul,_root_.map_prod,disc_map,shift_map,values_map,← derivative_map,he,hc,
    mul_ne_zero_iff,Finset.prod_ne_zero_iff,disc_test hm hh hv,shift_test hm hh hv,Avoid]

theorem groupPoly_ne [CharZero A] (hd : 2 ≤ d) (S : Finset A) (hs : ∀ s ∈ S, s ≠ 0) :
    groupPoly d S ≠ 0 := by
  let L := AlgebraicClosure A
  let f := algebraMap A L
  have hn : ∀ z ∈ S.image f, z ≠ 0 := by
    intro z hz
    obtain ⟨s,h,rfl⟩ := Finset.mem_image.mp hz
    exact (map_ne_zero_iff _ f.injective).mpr (hs _ h)
  obtain ⟨a,ha,h⟩ := shift_witness hd (S.image f) hn
  have ht := groupPoly_test hd S (single d a)
  rw [single_form hd] at ht
  intro he
  exact ht.mpr ⟨(trin_good hd ha).1,fun s h' => h _ (Finset.mem_image_of_mem _ h')⟩
    (by rw [he,map_zero])

theorem group [CharZero A] (hd : 2 ≤ d) (S : Finset A) (hs : ∀ s ∈ S, s ≠ 0)
    (v : Fin (d-1) → K) (hi : AlgebraicIndependent A v) :
    let F := form d v
    Simple F.derivative F ∧ (∀ s ∈ S, Avoid F (algebraMap A K s)) ∧
    {x | F.derivative.eval x = 0}.ncard = d-1 ∧
      (F.eval '' {x | F.derivative.eval x = 0}).ncard = d-1 := by
  have h := (groupPoly_test hd S v).mp (fun h => groupPoly_ne hd S hs
    (hi (h.trans (map_zero _).symm)))
  exact ⟨h.1,h.2,simple_count h.1 (by rw [natDegree_derivative,form_degree hd])⟩

end RPH.Critical
