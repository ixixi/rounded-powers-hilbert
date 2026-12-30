module

public import RPH.CriticalTests
public import RPH.CriticalForms

@[expose] public section


/-! Nonvanishing tests over the coefficient ring for the three pencils. -/
noncomputable section
open Polynomial
namespace RPH.Critical

variable {K R S : Type} [Field K] [CharZero K] [IsAlgClosed K] [CommRing R] [CommRing S]
variable {d : ℕ}

def freeGuard (d : ℕ) (F : R[X]) : R :=
  let T := values (d-1) d F.derivative F
  disc (d-1) T * T.eval (F.eval 0)

def pairGuard (d : ℕ) (F : R[X]) : R :=
  let T := values (d-1) d F.derivative F
  disc (d-1) T * (F.eval 2 - F.eval (-2)) * (T.eval (F.eval 2) * T.eval (F.eval (-2)))

def prodGuard (d : ℕ) (G : R[X]) : R :=
  disc d (values d d (numer G) (-G.derivative))

theorem freeGuard_map (d : ℕ) (F : R[X]) (φ : R →+* S) :
    φ (freeGuard d F) = freeGuard d (F.map φ) := by
  simp only [freeGuard,map_mul,disc_map,← eval_map_apply,values_map,derivative_map,map_zero]

theorem pairGuard_map (d : ℕ) (F : R[X]) (φ : R →+* S) :
    φ (pairGuard d F) = pairGuard d (F.map φ) := by
  simp only [pairGuard,map_mul,map_sub,disc_map,← eval_map_apply,values_map,derivative_map,
    map_neg,map_ofNat]

theorem prodGuard_map (d : ℕ) (G : R[X]) (φ : R →+* S) :
    φ (prodGuard d G) = prodGuard d (G.map φ) := by
  rw [prodGuard,prodGuard,disc_map,values_map,numer_map,Polynomial.map_neg,derivative_map]

def Free (F : K[X]) : Prop :=
  Simple F.derivative F ∧ ∀ x, F.derivative.eval x = 0 → F.eval x ≠ F.eval 0

def Pair (F : K[X]) : Prop :=
  Simple F.derivative F ∧ F.eval 2 ≠ F.eval (-2) ∧
    (∀ x, F.derivative.eval x = 0 → F.eval x ≠ F.eval 2) ∧
    (∀ x, F.derivative.eval x = 0 → F.eval x ≠ F.eval (-2))

theorem freeGuard_test (hd : 2 ≤ d) {F : K[X]} (hf : F.natDegree = d) :
    freeGuard d F ≠ 0 ↔ Free F := by
  have hh : F.derivative.natDegree = d-1 := by rw [natDegree_derivative,hf]
  have hm : 0 < d-1 := by omega
  simp only [freeGuard,mul_ne_zero_iff,disc_test hm hh hf.le,avoid_test hm hh hf.le,Free]

theorem pairGuard_test (hd : 2 ≤ d) {F : K[X]} (hf : F.natDegree = d) :
    pairGuard d F ≠ 0 ↔ Pair F := by
  have hh : F.derivative.natDegree = d-1 := by rw [natDegree_derivative,hf]
  have hm : 0 < d-1 := by omega
  simp only [pairGuard,mul_ne_zero_iff,disc_test hm hh hf.le,avoid_test hm hh hf.le,
    Pair,sub_ne_zero,and_assoc]

theorem prodGuard_test (hd : 2 ≤ d) {G : K[X]} (hm : G.Monic) (hg : G.natDegree = d) :
    prodGuard d G ≠ 0 ↔ Simple (numer G) (-G.derivative) := by
  exact disc_test (by omega) (numer_degree hd hm hg) (by
    rw [natDegree_neg,natDegree_derivative,hg]
    omega)

omit [CharZero K] in
theorem simple_count {H V : K[X]} (hs : Simple H V) (hh : H.natDegree = d) :
    {x | H.eval x = 0}.ncard = d ∧ (V.eval '' {x | H.eval x = 0}).ncard = d := by
  have he : {x | H.eval x = 0} = H.rootSet K := by
    ext x
    exact ⟨fun h => mem_rootSet.mpr ⟨hs.1.ne_zero,h⟩,fun h => (mem_rootSet.mp h).2⟩
  rw [hs.2.ncard_image,he,count hs.1 hh]
  exact ⟨rfl,rfl⟩

end RPH.Critical
