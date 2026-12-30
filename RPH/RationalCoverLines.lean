module

public import RPH.RationalCoverPower
public import RPH.CriticalFreeProd
public import RPH.CriticalPair

@[expose] public section


/-! The actual sets removed on the three lines of coefficients. -/
noncomputable section
open Polynomial
open scoped Classical
namespace RPH.RationalCover

variable {f : ℂ[X]} {d N : ℕ} {c : ℂ}

def imageRoots (p : ℂ[X]) (g : ℂ → ℂ) : Finset ℂ :=
  p.roots.toFinset.image g

theorem imageRoots_eq (p : ℂ[X]) (g : ℂ → ℂ) (hp : p ≠ 0) :
    ↑(imageRoots p g) = g '' {x | p.eval x = 0} := by
  ext x
  simp only [imageRoots, Finset.mem_coe, Finset.mem_image, Multiset.mem_toFinset,
    mem_roots hp, IsRoot.def, Set.mem_image, Set.mem_ofPred_eq]

def critical (f : ℂ[X]) := imageRoots f.derivative f.eval

def freePoints (f : ℂ[X]) := insert (f.eval 0) (critical f)

def prodPoints (f : ℂ[X]) :=
  imageRoots (Critical.numer f) (fun x => -f.eval x / x)

def pairPoints (f : ℂ[X]) :=
  insert (f.eval 2) (insert (f.eval (-2)) (critical f))

theorem critical_eq (h : Critical.Simple f.derivative f) :
    ↑(critical f) = f.eval '' {x | f.derivative.eval x = 0} :=
  imageRoots_eq _ _ h.1.ne_zero

theorem critical_mem (h : Critical.Simple f.derivative f) (x : ℂ)
    (hx : f.derivative.eval x = 0) : f.eval x ∈ critical f := by
  change f.eval x ∈ (↑(critical f) : Set ℂ)
  rw [critical_eq h]
  exact ⟨x, hx, rfl⟩

theorem critical_count (h : Critical.Simple f.derivative f) (he : f.natDegree = d) :
    (critical f).card = d - 1 := by
  rw [← Set.ncard_coe_finset, critical_eq h]
  exact (Critical.simple_count h (by rw [natDegree_derivative, he])).2

theorem freeLine (hd : 2 ≤ d) (hf : f.natDegree = d) (h : Critical.Free f) (hN : 0 < N) :
    (freePoints f).card = d ∧ Regular f 1 (freePoints f) d ∧
      AvoidZero f 1 (freePoints f) ∧ Regular (power f N) (power 1 N) (freePoints f) (d * N) := by
  have ht : f.eval 0 ∉ critical f := by
    intro he
    change f.eval 0 ∈ (↑(critical f) : Set ℂ) at he
    rw [critical_eq h.1] at he
    obtain ⟨x, hx, h0⟩ := he
    exact h.2 x hx h0
  have hr : Regular f 1 (freePoints f) d :=
    polynomial (by omega) hf fun x hx =>
      Finset.mem_insert_of_mem (critical_mem h.1 x hx)
  have hz : AvoidZero f 1 (freePoints f) := polynomial_avoid (Finset.mem_insert_self _ _)
  refine ⟨?_, hr, hz, hr.pow (by omega) hz hN⟩
  rw [freePoints, Finset.card_insert_of_notMem ht, critical_count h.1 hf]
  omega

theorem productLine (hd : 2 ≤ d) (hf : f.eval 0 ≠ 0) (h : Critical.Product d f)
    (hN : 0 < N) :
    (prodPoints f).card = d ∧ Regular (-f) X (prodPoints f) d ∧
      Regular (power (-f) N) (power X N) (prodPoints f) (d * N) := by
  have he : ↑(prodPoints f) =
      (fun x => -f.eval x / x) '' {x | (Critical.numer f).eval x = 0} :=
    imageRoots_eq _ _ h.2.2.2.2.1.ne_zero
  have hr : Regular (-f) X (prodPoints f) d := by
    refine fixedProduct hd h.2.1 hf fun x hx => ?_
    change (-f.derivative).eval x ∈ (↑(prodPoints f) : Set ℂ)
    rw [he]
    exact ⟨x, hx, (Critical.prod_value hf hx).2.symm⟩
  refine ⟨?_, hr, hr.pow (by omega) pole_avoid hN⟩
  rw [← Set.ncard_coe_finset, he]
  exact h.2.2.2.2.2.2.2.2

theorem pairLine (hd : 2 ≤ d) (hf : f.natDegree = d) (h : Critical.Pair f) :
    (pairPoints f).card = d + 1 ∧ Regular f 1 (pairPoints f) d ∧
      f.eval 2 ∈ pairPoints f ∧ f.eval (-2) ∈ pairPoints f := by
  have hu {v : ℂ} (hv : ∀ x, f.derivative.eval x = 0 → f.eval x ≠ v) :
      v ∉ critical f := by
    intro he
    change v ∈ (↑(critical f) : Set ℂ) at he
    rw [critical_eq h.1] at he
    obtain ⟨x, hx, h0⟩ := he
    exact hv x hx h0
  have hm := hu h.2.2.2
  have hp : f.eval 2 ∉ insert (f.eval (-2)) (critical f) :=
    fun hv => (Finset.mem_insert.mp hv).elim h.2.1 (hu h.2.2.1)
  refine ⟨?_, polynomial (by omega) hf ?_, Finset.mem_insert_self _ _,
    Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
  · rw [pairPoints, Finset.card_insert_of_notMem hp, Finset.card_insert_of_notMem hm,
      critical_count h.1 hf]
    omega
  · exact fun x hx => Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (critical_mem h.1 x hx))

end RPH.RationalCover
