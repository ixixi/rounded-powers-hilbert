module

public import RPH.RationalCoverLines
public import RPH.CriticalAffine

@[expose] public section


/-! Several shifted polynomials of the same degree over one punctured parameter line. -/
noncomputable section
open Polynomial
open scoped Classical
namespace RPH.RationalCover

variable {d : ℕ} {f : ℂ[X]} {c : ℂ} {V : Finset ℂ}

def shifted (f : ℂ[X]) (b u : ℂ) : ℂ[X] := -(f + C b + C u)

theorem shifted_equation (f : ℂ[X]) (b u c t : ℂ) :
    shifted f b u - C t * C c = -(f + C (c * t + b + u)) := by
  rw [shifted, map_add, map_add, map_mul]
  ring

theorem shifted_projection (f : ℂ[X]) (b u c : ℂ) (z : Total (shifted f b u) (C c) V) :
    (projection (shifted f b u) (C c) V z).val = -(f.eval z.val + b + u) / c := by
  simp only [projection, shifted, eval_neg, eval_add, eval_C]

theorem shifted_regular (hd : 0 < d) (hf : f.natDegree = d) (hc : c ≠ 0)
    (b u : ℂ) (hV : Critical.branches f c b u ⊆ (↑V : Set ℂ)) :
    Regular (shifted f b u) (C c) V d := by
  refine regular_of_degree hd ?_ ?_ (fun _ z _ => by rw [eval_C]; exact hc)
  · intro t
    rw [shifted_equation, natDegree_neg, natDegree_add_C, hf]
  · intro t z he hs
    rw [shifted_equation, eval_neg, neg_eq_zero] at he
    rw [shifted_equation, map_neg, eval_neg, neg_eq_zero] at hs
    exact t.property (hV ((Critical.branch_fiber hc b u t.val).mpr ⟨z, he, hs⟩))

def branchPoints (f : ℂ[X]) (c b u : ℂ) :=
  imageRoots f.derivative (fun x => -(f.eval x + b + u) / c)

theorem branchPoints_eq (h : Critical.Simple f.derivative f) (c b u : ℂ) :
    ↑(branchPoints f c b u) = Critical.branches f c b u :=
  imageRoots_eq _ _ h.1.ne_zero

theorem branchPoints_card (h : Critical.Simple f.derivative f) (hf : f.natDegree = d)
    (hc : c ≠ 0) (b u : ℂ) : (branchPoints f c b u).card = d - 1 := by
  have hi : Set.InjOn (fun x => -(f.eval x + b + u) / c) {x | f.derivative.eval x = 0} := by
    intro x hx y hy he
    exact h.2 hx hy (add_right_cancel (add_right_cancel
      (neg_injective ((div_left_inj' hc).mp he))))
  rw [← Set.ncard_coe_finset, branchPoints_eq h, Critical.branches, hi.ncard_image]
  exact (Critical.simple_count h (by rw [natDegree_derivative, hf])).1

def commonPoints (f : ℂ[X]) (c b : ℂ) (S : Finset ℂ) :=
  S.biUnion (branchPoints f c b)

theorem shifted_common (hd : 0 < d) (hf : f.natDegree = d)
    (h : Critical.Simple f.derivative f) (hc : c ≠ 0)
    (b : ℂ) (S : Finset ℂ) (u : ℂ) (hu : u ∈ S) :
    Regular (shifted f b u) (C c) (commonPoints f c b S) d := by
  apply shifted_regular hd hf hc
  rw [← branchPoints_eq h]
  exact fun _ hx => Finset.mem_biUnion.mpr ⟨u, hu, hx⟩

theorem common_count (h : Critical.Simple f.derivative f) (hf : f.natDegree = d)
    (hc : c ≠ 0) (b : ℂ) (S : Finset ℂ)
    (ha : ∀ u ∈ S, ∀ w ∈ S, u ≠ w → Critical.Avoid f (w - u)) :
    (commonPoints f c b S).card = S.card * (d - 1) := by
  have hd : (↑S : Set ℂ).PairwiseDisjoint (branchPoints f c b) := by
    intro u hu w hw hn
    change Disjoint (branchPoints f c b u) (branchPoints f c b w)
    rw [← Finset.disjoint_coe, branchPoints_eq h, branchPoints_eq h]
    exact Critical.branches_disjoint b hc (ha u hu w hw hn)
  simp only [commonPoints, Finset.card_biUnion hd, branchPoints_card h hf hc,
    Finset.sum_const, smul_eq_mul]

theorem groupLines (hd : 2 ≤ d) (S : Finset ℚ) (v : Fin (d - 1) → ℂ)
    (hi : AlgebraicIndependent ℚ v) (hc : c ≠ 0) (b : ℂ) :
    let F := Critical.form d v
    let U := S.image (algebraMap ℚ ℂ)
    let V := commonPoints F c b U
    V.card = S.card * (d - 1) ∧
      ∀ u ∈ U, Regular (shifted F b u) (C c) V d := by
  let D := ((S ×ˢ S).image (fun a => a.2 - a.1)).erase 0
  obtain ⟨h, ha, _⟩ := Critical.group hd D
    (fun _ he => (Finset.mem_erase.mp he).1) v hi
  have hf := Critical.form_degree hd v
  dsimp only
  refine ⟨?_, shifted_common (by omega) hf h hc b _⟩
  rw [common_count h hf hc, Finset.card_image_of_injective _ (algebraMap ℚ ℂ).injective]
  intro u hu w hw hn
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hw
  rw [← map_sub]
  apply ha
  exact Finset.mem_erase.mpr ⟨sub_ne_zero.mpr (fun he => hn (congrArg _ he.symm)),
    Finset.mem_image.mpr ⟨(x,y), Finset.mem_product.mpr ⟨hx,hy⟩, rfl⟩⟩

end RPH.RationalCover
